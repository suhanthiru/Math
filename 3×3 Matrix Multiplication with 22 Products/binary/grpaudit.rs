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
fn canon(stem:&str)->BTreeSet<Key>{
    let d=std::fs::read(format!("{}.bin",stem)).unwrap();assert_eq!(d.len()%102,0);
    let mut seen=BTreeMap::new();
    for r in d.chunks_exact(102){
        let s=r.chunks_exact(6).map(|t|std::array::from_fn(|j|u16::from_le_bytes([t[2*j],t[2*j+1]])as usize)).collect::<Vec<Term>>();
        assert!(s.windows(2).all(|p|p[0][0]<=p[1][0]));
        seen.entry(group(&s,273,273)).or_insert(s);
    }
    let gs=gl();let h=gs.iter().map(|&x|(x,*gs.iter().find(|&&y|mul(x,y)==273).unwrap())).collect::<Vec<_>>();
    assert_eq!(h.len(),168);
    let mut all=BTreeSet::new();
    for (_,s)in &seen{all.insert(h.iter().map(|&(x,y)|group(s,x,y)).min().unwrap());}
    println!("{} terms {} groups {} normalized {}",stem,d.len()/102,seen.len(),all.len());
    all
}
fn main(){
    for i in [414,416]{
        let a=canon(&format!("full{}",i));let b=canon(&format!("grp{}",i));
        assert!(a==b)
    }
}
