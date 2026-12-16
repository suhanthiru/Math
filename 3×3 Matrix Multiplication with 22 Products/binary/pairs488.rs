mod residualcap;mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod marked;
use space::*;
use marked::*;
use std::collections::{BTreeMap,BTreeSet};
fn main(){
    let q=newq(273,&[]);let m=Mark::new(&q,&[488,491],21);
    let mut ids=[[0;255];255];for f in &q.flats{if f.pts.len()==3{for &i in &f.pts{for &j in &f.pts{ids[i][j]=f.id}}}}
    let mut hist=BTreeMap::new();
    for (n,&seed) in m.seeds.iter().enumerate(){
        let u=ones(seed).map(|i|m.high[i]).collect::<Vec<_>>();
        let labels=u.iter().map(|&i|q.pid[i]).collect::<Vec<_>>();
        let mut pairs=vec![];
        for &i in &u{for &j in &u{if i<j{pairs.push(ids[i][j])}}}pairs.sort();
        let group=if labels.contains(&491){1}else if pairs.contains(&468){2}else if pairs.contains(&474){3}else{0};
        if group!=1{println!("{} {} {:?} {:?} {:?}",n,group,u.iter().map(|&i|q.points[i]).collect::<Vec<_>>(),labels,pairs)}
        *hist.entry((u.len(),group)).or_insert(0)+=1
    }
    println!("counts {:?}",hist)
}
