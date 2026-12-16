//! Six products in a physical row of T_p with p modulo that row of matrix rank 1.
//! Unrestricted over F2 within this case. The top row of p is one of 0,2,4,6.
//! Column zero of C is either zero or d on the 15 exterior products.
//! The table has 1,298,515 unordered certificates, 14 terms apiece.
use std::io::{BufRead,BufReader};
use std::collections::BTreeMap;
#[inline(always)]
fn col(c:u16,i:u32)->usize{
    let x=(c>>i)as usize;(x&1)|((x&8)>>2)|((x&64)>>4)
}
#[inline(always)]
fn bd(b:u16,d:usize)->usize{
    let u=(b as usize)&(73*d);let v=u^(u>>1)^(u>>2); (v&1)|((v&8)>>2)|((v&64)>>4)
}
fn e0(d:usize)->u16{((d&1)|((d&2)<<2)|((d&4)<<4))as u16}
fn unpack(w:usize)->u16{(e0(w&7)<<1)|(e0(w>>3)<<2)}
fn simple(x:u64)->Option<(u16,u16)>{
    assert!(x!=0);
    let mut y=x;
    while y&511==0{y>>=9}
    let v=y&511;y>>=9;
    while y!=0{let t=y&511;if t!=0&&t!=v{return None}y>>=9}
    let mut p=0;
    for i in 0..5{if (x>>(9*i))&511!=0{p|=1<<(4+i)}}
    Some((p,v as u16))
}
#[inline(always)]
fn prod(x:usize,y:usize)->u32{
    (((x&1)|((x&2)<<6)|((x&4)<<12))*y)as u32
}
#[derive(Default)]
struct Linear{p:[u64;21],depend:[u16;15],dim:usize}
impl Linear{
    #[inline(always)]
    fn red(&self,mut v:u64)->u64{
        let mut add=0;
        while (v as u32)!=0{
            let j=v.trailing_zeros()as usize;
            if self.p[j]!=0{v^=self.p[j]}
            else{add|=1<<j;v&=v-1}
        }
        add|v
    }
    #[inline]
    fn add(&mut self,v:u32,i:usize){
        let mut z=v as u64|(1<<(32+i));
        while (z as u32)!=0{
            let j=z.trailing_zeros()as usize;
            let a=self.p[j];
            if a==0{self.p[j]=z;return}
            z^=a
        }
        self.depend[self.dim]=(z>>32)as u16;self.dim+=1
    }
}
#[derive(Clone,Copy,Default)]
struct List{
    a:[u16;15],b:[u16;15],c:[u16;15],packed:[usize;15]
}
#[derive(Debug,Default)]
struct Counts{
    lists:u64,simples:u64,strong:u64,pd:u64,choices:u64,rows:u128,
    hist:BTreeMap<(u32,u32,usize,usize),u64>,
}
fn run(s:&List,mask:u16,h:&mut Counts){
    let mut pts=[0u16;15];
    let mut n=0;let mut m=mask;
    while m!=0{
        let i=m.trailing_zeros() as usize;m&=m-1;
        if n==0||s.a[i]!=pts[n-1]{pts[n]=s.a[i];n+=1}
    }
    if mask.count_ones()<4{return}
    h.strong+=1;
    for d in 1..8{
        let mut images=0u32;let mut vecs=[0usize;15];
        for j in 0..15{
            vecs[j]=bd(s.b[j],d);
            if mask>>j&1!=0{images|=1<<vecs[j]}
        }
        if images&!1u32==0{continue}
        let mut live=images&!1u32;
        let a=live.trailing_zeros();live&=live-1;
        if live==0{continue}
        let b=live.trailing_zeros();live&=live-1;
        if live&!(1<<(a^b))==0{continue}
        h.pd+=1;
        let mut el=Linear::default();
        for j in 0..15{el.add(prod(vecs[j],(s.packed[j]<<1)|((mask>>j)as usize&1)),j)}
        let corr=el.red((d*2)as u64);
        let mut terms=[[0u64;3];7];
        for j in 0..3{for i in 0..7{terms[i][j]=el.red(1u64<<(7*j+i))}}
        let mut z=terms[0];
        for k in 0..64{
            if k!=0{
                let i=(k as u32).trailing_zeros()as usize+1;
                for j in 0..3{z[j]^=terms[i][j]}
            }
            if z[0]as u32!=0{continue}
            if (z[1]as u32!=0&&z[1]as u32!=corr as u32)||(z[2]as u32!=0&&z[2]as u32!=corr as u32){continue}
            for p in [0usize,2,4,6]{
                let y=z[1]^(if p&2!=0{corr}else{0});
                let t=z[2]^(if p&4!=0{corr}else{0});
                if (y|t) as u32!=0{continue}
                h.choices+=1;h.rows+=1u128<<(3*el.dim);
                *h.hist.entry((mask.count_ones(),n as u32,el.dim,if p==0{1}else{2})).or_default()+=1;
            }
        }
    }
}
fn search(mut s:List,h:&mut Counts){
    h.lists+=1;
    let mut v=[0u64;14];
    for i in 0..14{
        assert!(s.a[i]!=0&&s.a[i]&15==0&&s.c[i]&73==0);
        s.packed[i]=col(s.c[i],1)|(col(s.c[i],2)<<3);
        assert_eq!(unpack(s.packed[i]),s.c[i]);
        for j in 0..5{if s.a[i]>>(4+j)&1!=0{v[i]|=(s.b[i]as u64)<<(9*j)}}
    }
    let mut x=0;
    for t in 1u16..16384{
        x^=v[t.trailing_zeros()as usize];
        if let Some((a,b))=simple(x){
            let m=t^(t>>1);if m.count_ones()<3{continue}
            h.simples+=1;
            s.a[14]=a;s.b[14]=b;
            run(&s,m|16384,h);
        }
    }
}
fn main(){
    let a:Vec<String>=std::env::args().skip(1).collect();
    let skip=a[0].parse::<usize>().unwrap();let n=a[1].parse::<usize>().unwrap();
    let mut h=Counts::default();
    let start=std::time::Instant::now();
    let reader=BufReader::new(std::fs::File::open("projected248.txt").unwrap());
    for l in reader.lines().skip(skip).take(n){
        let l=l.unwrap();let v:Vec<u16>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();assert_eq!(v.len(),42);
        let mut s=List::default();for i in 0..14{s.a[i]=v[3*i];s.b[i]=v[3*i+1];s.c[i]=v[3*i+2]}
        search(s,&mut h)
    }
    println!("{:?} {:.3}s",h,start.elapsed().as_secs_f64());
}
