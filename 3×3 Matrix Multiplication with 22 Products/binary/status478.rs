//! List the exact exceptional multiplicity in each 478 bucket.
mod space;mod line484;mod solve;mod complete;mod general;mod plan;
use general::*;
fn main(){
    let q=setup(&annihilator(478),&[210,240,241,363,400,409]);
    assert_eq!(space::span(&q.base),[0,1,2,3]);
    let p=q.index[4];assert_eq!(q.pid[p],410);assert_eq!(q.plb[p],15);
    for (i,c) in plan::cases(&q).iter().enumerate(){
        assert!(!c.low.contains(&p));
        println!("{} {} {} {}",i,c.fixed.iter().filter(|&&v|v==p).count(),c.fixed.len(),c.group.len());
    }
}
