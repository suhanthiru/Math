//! Compare grouped solutions with the full enumeration under GL(3,2).
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::collections::{BTreeMap,BTreeSet};
type Key=Vec<(usize,M)>;
fn group(s:&[Term],x:usize,y:usize)->Key{
    let mut g:Key=vec![];
    for &[a,b,c]in s{
        if g.last().map(|x|x.0)!=Some(a){g.push((a,0))}
        g.last_mut().unwrap().1^=atom(mul(b,x),mul(y,c))
    }
    g
}
use std::io::Write;
fn reduce_group(stem:&str,out:&str){
    let d=std::fs::read(format!("{}.bin",stem)).unwrap();assert_eq!(d.len()%102,0);
    let mut seen=BTreeMap::new();
    for r in d.chunks_exact(102){
        let s=r.chunks_exact(6).map(|t|std::array::from_fn(|j|u16::from_le_bytes([t[2*j],t[2*j+1]])as usize)).collect::<Vec<Term>>();
        assert!(s.windows(2).all(|p|p[0][0]<=p[1][0]));
        seen.entry(group(&s,273,273)).or_insert(s);
    }
    let gs=gl();let h=gs.iter().map(|&x|(x,*gs.iter().find(|&&y|mul(x,y)==273).unwrap())).collect::<Vec<_>>();
    assert_eq!(h.len(),168);
    let mut reps=BTreeMap::new();
    for (k,s)in &seen{
        let i=h.iter().map(|&(a,b)|group(s,a,b)).min().unwrap();
        assert!(i<=*k);
        reps.entry(i).or_insert(s);
    }
    let mut file=std::io::BufWriter::new(std::fs::File::create(out).unwrap());
    for (_,s)in &reps{
        for t in s.iter(){for &u in t{file.write_all(&(u as u16).to_le_bytes()).unwrap()}}
    }
    println!("{} terms {} groups {} normalized {}",stem,d.len()/102,seen.len(),reps.len());
}
fn main(){
    let mut it=std::env::args().skip(1);
    while let Some(v)=it.next(){reduce_group(&v,&it.next().unwrap())}
}
