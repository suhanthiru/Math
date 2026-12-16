//! Marginal and conditional capacities at a quotient.
mod residualcap;mod space;mod line484;mod solve;mod complete;mod general;
use general::*;
use std::collections::BTreeMap;
fn main(){
    for a in std::env::args().skip(1){
        let arg=a.split(',').map(|v|v.parse::<usize>().unwrap()).collect::<Vec<_>>();
        let mut better=vec![210,240,241,363,400,409,467,468,477,484];better.extend_from_slice(&arg[1..]);
        let mut q=setup(&annihilator(arg[0]),&better);
        let mr=q.low();let diff=residualcap::condition(&mut q,false);
        let mut count=BTreeMap::new();
        for (i,r)in mr.iter().enumerate(){
            *count.entry((*r,q.lb as i32-q.plb[i]as i32,q.pid[i])).or_insert(0)+=1
        }
        println!("{} rank {} changes {}",a,q.lb,diff.len());
        for r in 1..=3{
            let row=count.iter().filter(|&(&(v,_,_),_)|v==r).map(|(&(_,c,id),n)|format!("{}x{}({})",id,n,c)).collect::<Vec<_>>();
            println!("{} {}",r,row.join(" "))
        }
    }
}

