//! Paired spans for the rank-14 residual with first factors in bits 4..8.
//! Produce one representative per orbit under the inner GL(3).
#![allow(dead_code)]
mod space;
use space::*;
use std::io::Write;
use std::collections::{BTreeMap,BTreeSet};
type T=[usize;3];
type Key=[u64;14];
fn pair(mut a:usize,b:usize)->u64{
    let mut z=0;
    while a!=0{z|=(b as u64)<<(9*a.trailing_zeros());a&=a-1}
    z
}
fn rep(data:&[T;14],tr:&[usize])->Key{
    let mut p=[0u64;45];let mut z=0u64;
    for &[a,b,_]in data{
        let mut v=pair(a>>4,tr[b]);
        while v!=0{
            let i=v.trailing_zeros()as usize;
            if p[i]==0{p[i]=v;z|=1<<i;break}
            v^=p[i]
        }
    }
    assert_eq!(z.count_ones(),14);
    let mut out=[0;14];
    for j in 0..14{
        let k=z.trailing_zeros()as usize;z&=z-1;
        out[j]=p[k];
        for i in 0..j{if out[i]>>k&1!=0{out[i]^=p[k]}}
    }
    out
}
fn simple(x:u64)->bool{
    let t=(x>>(9*(x.trailing_zeros()/9)))&511;
    (0..5).all(|k|{let v=(x>>(9*k))&511;v==0||v==t})
}
fn info(k:&Key)->(u32,[u32;6],u32){
    let mut a=0;
    let mut d=[0usize;32];
    let mut n=0;
    for i in 1usize..16384{
        a^=k[i.trailing_zeros()as usize];
        if simple(a){
            let t=(0..5).fold(0,|t,j|t|(((a>>(9*j))&511!=0)as usize)<<j);
            n+=1;d[t]+=1
        }
    }
    let mut b=[0u32;6];let mut r=0;
    for v in d{
        let x=(v+1).ilog2();
        assert_eq!(1<<x,v+1);b[x as usize]+=1;
        r+=x;
    }
    (n,b,r)
}
fn main(){
    let mut it=std::env::args().skip(1);
    let p=std::fs::read(it.next().unwrap()).unwrap();assert_eq!(p.len()%84,0);
    let mut m=BTreeMap::new();let g=(0..512).collect::<Vec<_>>();
    for r in p.chunks_exact(84){
        let t:[T;14]=std::array::from_fn(|i|std::array::from_fn(|j|{let k=6*i+2*j;u16::from_le_bytes([r[k],r[k+1]])as usize}));
        m.entry(rep(&t,&g)).or_insert(t);
    }
    let mut f=std::io::BufWriter::new(std::fs::File::create(it.next().unwrap()).unwrap());
    println!("records {} paired spaces {}",p.len()/84,m.len());
    let gs=gl().iter().map(|&k|(0..512).map(|x|mul(x,k)).collect::<Vec<_>>()).collect::<Vec<_>>();
    let mut count=0;let mut hist=BTreeMap::new();let mut a=BTreeMap::new();let mut u=BTreeMap::new();
    let mut n=0;
    while let Some((k,t))=m.pop_first(){
        let mut z=1;
        for v in &gs{z+=m.remove(&rep(&t,v)).is_some()as u32}
        for c in t{for y in c{f.write_all(&(y as u16).to_le_bytes()).unwrap()}}
        let (np,types,r)=info(&k);*hist.entry((np,r)).or_insert(0usize)+=1;
        *a.entry(types).or_insert(0usize)+=1;*u.entry(z).or_insert(0usize)+=1;
        count+=1;n+=z
    }
    println!("covered {} representatives {} distribution {:?}",n,count,hist);
    println!("types {:?}",a);
    println!("sizes {:?}",u);
}
