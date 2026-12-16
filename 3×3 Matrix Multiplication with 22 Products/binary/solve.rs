//! Completion primitives. A slice is stored as its nine columns in B,
//! indexed by the row-major trace factor C, i.e. coordinates (k,i).
#![allow(dead_code)]
use crate::space::*;
use crate::line484::*;
pub type Mat=[u16;9];
pub fn matrix(x:usize)->Mat{
    std::array::from_fn(|h|{
        let (k,i)=(h/3,h%3);
        let r=x>>(3*i);
        (((r&1)|((r&2)<<2)|((r&4)<<4))<<k) as u16
    })
}
pub fn prod(b:u16,c:u16)->Mat{
    std::array::from_fn(|j|b*(((c as usize)>>j&1) as u16))
}
pub fn plus(a:&Mat,b:&Mat)->Mat{std::array::from_fn(|j|a[j]^b[j])}
pub fn mrank(m:&Mat)->usize{
    let mut g=[0;16];let mut r=0;
    for &v in m{
        let mut x=v;
        while x!=0{
            let j=x.ilog2() as usize;
            if g[j]==0{r+=1;g[j]=x;break}
            x^=g[j]
        }
    }
    r
}
pub fn pnext(x:&mut u128)->usize{let j=x.trailing_zeros();*x&=*x-1;j as usize}
pub fn bnext(x:&mut u64)->usize{let j=x.trailing_zeros();*x&=*x-1;j as usize}
pub fn pair_orbits()->Vec<(u16,u16)>{
    let gl=gl();
    let mut rs=vec![];let mut visited=0;
    for b in 1..512{
        let mut br=vec![];let mut ok=true;
        for &g in &gl{
            let h=mul(b,g);
            if h<b{ok=false;break}
            if h==b{br.push(g)}
        }
        if !ok{continue}
        for c in 1..512{
            let mut stab=0;let mut ok=true;
            for &g in &br{
                let h=mul(g,c);
                if h<c{ok=false;break}
                if h==c{stab+=1}
            }
            if ok{
                rs.push((b as u16,c as u16));
                visited+=168/stab;
            }
        }
    }
    assert_eq!(visited,511*511);rs
}
pub struct Root{
    pub pairs:Vec<(u16,u16)>, pub active:[u128;46],pub masks:[u128;4],
    pub cols:Vec<Mat>, pub wt:Vec<i8>,
    pub sl:Vec<Vec<u64>>,pub ti:Vec<Vec<u64>>,pub all:Vec<u64>,
}
impl Root{
    pub fn new()->Root{Self::for_forms(forms())}
    pub fn for_forms(mut fs:Vec<usize>)->Root{
        let pairs=pair_orbits();
        assert!(fs.len()<=128);fs.resize(128,0);let cols:Vec<Mat>=fs.iter().map(|&x|matrix(x)).collect();
        let mut masks=[0;4];let mut active=[0u128;46];let mut wt=vec![0;128];
        let mut ti=vec![];let mut sl=vec![];
        let blocks=pairs.len().div_ceil(64);
        for (j,&f) in fs.iter().enumerate(){
            let r=rank(f);masks[r]|=1<<j;wt[j]=(r*3) as i8;
            assert_eq!(mrank(&cols[j]),r*3);
            for (i,&x) in order().iter().enumerate(){active[i]|=(parity(f&x) as u128)<<j}
            let mut t=vec![0u64;blocks];let mut s=t.clone();
            for (h,&(b,c)) in pairs.iter().enumerate(){
                let l=mrank(&plus(&cols[j],&prod(b,c)));
                if l<3*r{t[h/64]|=1<<(h%64)}
                if l<=3*r{s[h/64]|=1<<(h%64)}
            }
            ti.push(t);sl.push(s)
        }
        let mut all=vec![u64::MAX;blocks];
        if pairs.len()%64!=0 {all[blocks-1]=(1<<(pairs.len()%64))-1}
        Root{pairs,active,masks,cols,wt,sl,ti,all}
    }
    #[inline]
    pub fn add(&self,mut m:u64)->[u128;5]{
        let mut a=[0u128;5];
        while m!=0{
            let mut x=self.active[bnext(&mut m)];
            for z in &mut a{let y=*z&x;*z^=x;x=y}
        }a
    }
    pub fn stat(&self,m:u64)->(u128,u128){
        let [a,b,c,d,e]=self.add(m);
        let [_,f,g,h]=self.masks;
        let t=((f& a& b&!c&!d)|(g&!a& b&c&!d)|(h& a&!b&!c& d))&!e;
        let s=((f&!a&!b& c&!d)|(g& a& b&c&!d)|(h&!a& b&!c& d))&!e;
        (t,s)
    }
    pub fn select(&self,m:u64,mut t:u128,mut s:u128,out:&mut Vec<u64>)->(usize,u32){
        let mut best=usize::MAX;let mut bn=u32::MAX;
        let mut rest=m;
        let t0=t;let s0=s&!self.masks[3];
        // For rank 9 a slack-one slice imposes no restriction.
        let mut a=[0u64;64];let n=self.all.len();assert!(n<=a.len());
        while rest!=0 {
            let i=bnext(&mut rest);
            if i>=40&&i%2==1{continue}
            t=t0&self.active[i];s=s0&self.active[i];
            let Some((first,m2))=(if t!=0{Some((&self.ti,pnext(&mut t)))}else if s!=0{Some((&self.sl,pnext(&mut s)))}else{None})else{
                if best==usize::MAX{best=i;bn=self.pairs.len() as u32;out.clone_from(&self.all);}
                continue;
            };
            a[..n].copy_from_slice(&first[m2]);
            while t!=0{
                let v=&self.ti[pnext(&mut t)];
                for (z,&y) in a[..n].iter_mut().zip(v){*z&=y}
            }
            while s!=0{
                let v=&self.sl[pnext(&mut s)];
                for (z,&y) in a[..n].iter_mut().zip(v){*z&=y}
            }
            let count:u32=a[..n].iter().map(|x|x.count_ones()).sum();
            if count<bn{best=i;bn=count;out.clear();out.extend_from_slice(&a[..n]);if bn==0{return (best,bn)}}
        }
        (best,bn)
    }
}
pub fn each_bin(path:&str,mut f:impl FnMut(u64)->bool){
    use std::io::Read;
    let mut h=std::io::BufReader::new(std::fs::File::open(path).unwrap());
    assert_eq!(h.get_ref().metadata().unwrap().len()%8,0);
    let mut b=[0u8;8];
    while h.read_exact(&mut b).is_ok(){if !f(u64::from_le_bytes(b)){break}}
}


