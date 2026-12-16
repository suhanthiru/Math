//! Estimate the profile cost at 488 with rank 20 for three-space 474.
mod space;mod line484;mod solve;mod complete;mod general;mod residualcap;
#[path="plan488.rs"]mod plan;
mod mitm;
use general::*;use plan::*;use std::collections::BTreeMap;
fn main(){
 let mut q=setup(&annihilator(488),&[210,240,241,363,400,409,467,468,474,477,484]);
 residualcap::condition(&mut q,false);
 let all=cases(&q);println!("seeds {}",all.len());
 let mut cnt=BTreeMap::new();let mut biggest=vec![];
 for (i,c)in all.iter().enumerate(){
    let d=c.fixed.len();let h=c.fixed.iter().filter(|&&p|[457,461].contains(&q.pid[p])).count();
    let w=combinations(c.low.len(),c.size)/c.group.len()as f64;
    let t=cnt.entry((h,(d-h)/2)).or_insert((0u64,0f64));t.0+=1;t.1+=w;
    biggest.push((w as u64,i));
 }
 for ((h,d),(k,z))in cnt{println!("{} {} cases {} {:.3e}",h,d,k,z)}
 biggest.sort_unstable();biggest.reverse();
 for (w,i)in biggest.into_iter().take(15){
  let c=&all[i];
  println!("{} key {:x} raw {} n {} sz {} group {} guards {}",i,c.key,w,c.low.len(),c.size,c.group.len(),c.guards.len())
 }
}

