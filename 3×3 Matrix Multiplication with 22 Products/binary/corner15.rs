//! Optimal 17-dimensional paired spaces for the two remaining planes.
//! The input is the entire list of optimal projected triples in class 248.
//! Build the first 14 directions and add a top-row coordinate over F_2.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::collections::{HashMap,BTreeMap,HashSet};
use std::io::{BufRead,BufReader,BufWriter,Write};
type Row=[Term;14];
type Full=[Term;17];
fn bp(t:usize,v:usize)->usize{(t&1)*v|((t>>1)&1)*(v<<3)|((t>>2)&1)*(v<<6)}
fn res(t:usize,b:usize)->usize{b^bp(t,b>>(3*t.trailing_zeros())&7)}
fn ab(mut a:usize,b:usize)->u64{
    let mut z=0;
    while a!=0{z|=(b as u64)<<(9*a.trailing_zeros());a&=a-1}z
}
fn canonical<const N:usize>(s:&[Term;N],shr:usize)->[u64;N]{
    let mut p=[0u64;54];let mut z=0u64;
    for &[a,b,_]in s{
        let mut v=ab(a>>shr,b);
        while v!=0{
            let i=v.trailing_zeros()as usize;
            if p[i]==0{p[i]=v;z|=1<<i;break}
            v^=p[i]
        }
    }
    assert_eq!(z.count_ones(),N as u32);
    let mut out=[0;N];
    for j in 0..N{
        let k=z.trailing_zeros()as usize;z&=z-1;
        out[j]=p[k];
        for i in 0..j{if out[i]>>k&1!=0{out[i]^=p[k]}}
    }
    out
}
fn simples(s:&Row)->Vec<(usize,usize)>{
    let mut v=vec![];
    let q=s.map(|[a,b,_]|ab(a>>4,b));
    let mut w=0u64;
    for i in 1usize..16384{
        w^=q[i.trailing_zeros()as usize];
        let mut x=w;let mut a=0;let mut b=0;
        while x!=0{
            let j=x.trailing_zeros()as usize/9;
            let c=(x>>(9*j))&511;
            if b!=0&&b!=c{break}
            b=c;a|=16<<j;x^=c<<(9*j)
        }
        if x==0{v.push((a,b as usize))}
    }
    v
}
struct Outer{a:[usize;512],b:[usize;512],c:[usize;512]}
struct Group{
    acts:Vec<Outer>,right:Vec<[usize;512]>,left:Vec<[usize;512]>,
    min:[usize;512],hit:Vec<Vec<usize>>
}
impl Group{
    fn new()->Self{
        let g=gl();
        let inv=g.iter().map(|&x|*g.iter().find(|&&y|mul(x,y)==273).unwrap()).collect::<Vec<_>>();
        let mut acts=vec![];
        // Lower two rows may use a shear fixing e_1.  The first row of
        // the middle transformation must be (1,0,0).
        for h in [273,273^32]{
            assert_eq!(mul(h,h),273);
            for (j,&q)in g.iter().enumerate(){
                if q&7!=1{continue}
                let a=std::array::from_fn(|x|mul(mul(h,x),inv[j])&496);
                let b=std::array::from_fn(|x|mul(q,x));
                let c=std::array::from_fn(|x|mul(x,h));
                for &x in &[1,2,4,8]{assert_eq!(a[x],0)}
                acts.push(Outer{a,b,c})
            }
        }
        assert_eq!(acts.len(),48);
        let right=g.iter().map(|&x|std::array::from_fn(|y|mul(y,x))).collect::<Vec<[usize;512]>>();
        let left=inv.iter().map(|&x|std::array::from_fn(|y|mul(x,y))).collect::<Vec<_>>();
        let min=std::array::from_fn(|j|right.iter().map(|a|a[j]).min().unwrap());
        let hit=(0..512).map(|j|(0..168).filter(|&k|right[k][j]==min[j]).collect()).collect();
        Self{acts,right,left,min,hit}
    }
    fn norm(&self,v:&[(usize,usize)])->(Vec<u32>,(usize,usize)){
        let mut first=vec![];let mut order=vec![];let mut tmp=vec![0;v.len()];
        for (j,o)in self.acts.iter().enumerate(){
            for (a,&(i,_))in tmp.iter_mut().zip(v){*a=o.a[i]}
            tmp.sort_unstable();
            if first.is_empty()||tmp<first{first.clone_from(&tmp);order.clear()}
            if tmp==first{order.push(j)}
        }
        let mut best=vec![];let mut pair=(0,0);
        let mut q=vec![0;v.len()];
        for i in order{
            let o=&self.acts[i];
            let mut bb=[false;168];let mut smallest=512;
            for &(a,b)in v{
                if o.a[a]!=first[0]{continue}
                let x=o.b[b];let t=self.min[x];
                if t<smallest{bb.fill(false);smallest=t}
                if t==smallest{for &j in &self.hit[x]{bb[j]=true}}
            }
            for j in 0..168{
                if !bb[j]{continue}
                for (x,&(a,b))in q.iter_mut().zip(v){*x=((o.a[a]<<9)|self.right[j][o.b[b]])as u32}
                q.sort_unstable();
                if best.is_empty()||q<best{best.clone_from(&q);pair=(i,j)}
            }
        }
        (best,pair)
    }
    fn transform(&self,s:&Row,(i,j):(usize,usize))->Row{
        let o=&self.acts[i];
        let mut d=s.map(|[a,b,c]|[o.a[a],self.right[j][o.b[b]],self.left[j][o.c[c]]]);
        d.sort_unstable();d
    }
}
fn verify14(s:&Row){
    assert!(s.iter().all(|&[a,b,c]|a>0&&a&15==0&&b>0&&b<512&&c>0&&c<512&&c&73==0));
    for j in 4..9{assert_eq!(residual(s,1<<j),0)}
}

// Drop the column-zero coordinates of the third factor.
fn compress(x:usize)->usize{(x>>1&3)|(x>>2&12)|(x>>3&48)}
fn bd(b:usize,d:usize)->usize{
    ((0..3).map(|j|(parity((b>>(3*j))&d)as usize)<<j)).sum()
}
fn eliminate(m:&mut [usize],mut v:usize)->bool{
    while v!=0{
        let i=v.trailing_zeros()as usize;
        if m[i]==0{m[i]=v;return true}
        v^=m[i]
    }false
}
fn rem(m:&[usize],mut x:usize)->usize{
    let mut y=0;
    while x!=0{
        let i=x.trailing_zeros()as usize;
        if m[i]==0{y|=1<<i;x&=x-1}
        else{x^=m[i]}
    }y
}
fn test(s:&Row,x:usize,v:usize,d:usize)->Option<(usize,usize)>{
    let mut m=[0usize;21];let mut n=0;
    for (i,&[_,b,c])in s.iter().enumerate(){
        let z=bd(b,d);
        let y=(z&1)|((z&2)<<6)|((z&4)<<12);
        if eliminate(&mut m,y*(v>>i&1|compress(c)<<1)){n+=1}
    }
    let z=bd(x,d);
    if eliminate(&mut m,(z&1)|((z&2)<<6)|((z&4)<<12)){n+=1}
    // For each row e_j of the identity require e_j (1,w)^T in span.
    let mut e=[0usize;63];
    let r=|u:usize|rem(&m,u)|(rem(&m,u<<7)<<21)|(rem(&m,u<<14)<<42);
    for j in 1..7{eliminate(&mut e,r(1<<j));}
    if rem(&e,r(1))!=0{return None}
    Some((n,e.iter().filter(|&&x|x!=0).count()))
}
#[derive(Default,Debug)]
struct Total{bases:u64,extras:u64,large:u64,directions:u64,success:u64,by:BTreeMap<(usize,usize),u64>}
fn check(s:&Row,g:&[(usize,usize)],st:&mut Total,fp:&mut impl Write){
    st.bases+=1;
    let mut p=[0usize;59];
    for (i,&[a,b,_])in s.iter().enumerate(){
        assert!(eliminate(&mut p,(ab(a>>4,b)as usize)|(1usize<<(45+i))))
    }
    for &(a,b)in g{
        let v=rem(&p,ab(a>>4,b)as usize&((1<<45)-1))>>45;
        if v.count_ones()==1{continue}
        assert_ne!(v,0);
        st.extras+=1;
        let mut u=[0;9];let mut r=0;
        for(i,&[_,c,_])in s.iter().enumerate(){if v>>i&1!=0&&eliminate(&mut u,c){r+=1}}
        assert_eq!(rem(&u,b),0);
        if r<3{continue}
        st.large+=1;
        for d in 1..8{
            let mut h=[0;3];
            for &y in &u{eliminate(&mut h,bd(y,d));}
            if h.contains(&0){continue}
            st.directions+=1;
            if let Some(w)=test(s,b,v,d){
                st.success+=1;*st.by.entry(w).or_insert(0)+=1;
                for q in [a,b,v,d].into_iter().chain(s.iter().flatten().copied()){
                    fp.write_all(&(q as u16).to_le_bytes()).unwrap();
                }
            }
        }
    }
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let mut fp=BufWriter::new(std::fs::File::create(&args[1]).unwrap());
    let mut raw=HashMap::new();let mut norm=HashMap::new();let mut ordered=HashSet::new();
    let grp=Group::new();let mut st=Total::default();
    for (i,l)in BufReader::new(std::fs::File::open(&args[0]).unwrap()).lines().enumerate(){
        let u=l.unwrap();let mut p=u.split_whitespace();
        let s:Row=std::array::from_fn(|_|std::array::from_fn(|_|p.next().unwrap().parse::<usize>().unwrap()));
        assert!(p.next().is_none());verify14(&s);
        let tr=*raw.entry(canonical(&s,4)).or_insert_with(||grp.norm(&simples(&s)).1);
        let s=grp.transform(&s,tr);
        if ordered.insert(s.map(|[a,b,_]|((a<<9)|b)as u32)){
            verify14(&s);let pts=norm.entry(canonical(&s,4)).or_insert_with(||simples(&s));
            check(&s,pts,&mut st,&mut fp)
        }
        if i&131071==131071{println!("{} {} {} {:?}",i+1,raw.len(),norm.len(),st)}
    }
    fp.flush().unwrap();
    println!("all {} {} {:?}",raw.len(),norm.len(),st);
    assert_eq!((raw.len(),norm.len(),ordered.len()),(41184,10397,686853));
}

