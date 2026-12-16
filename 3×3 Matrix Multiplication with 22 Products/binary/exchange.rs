//! List rows where the paired span might admit a large simple relation.
mod space;mod line484;mod solve;mod complete;mod general;
use general::*;
use space::*;
use std::collections::{BTreeMap,HashSet};
fn main(){
    for p in std::env::args().skip(1){
        let id:usize=p.parse().unwrap();
        let q=setup(&annihilator(id),&[]);
        let mut en=Small::new(&q);
        let mut hist=BTreeMap::new();let mut bad=0;
        let rules=q.flats.iter().map(|t|((q.lb-t.lb)as u32,t.pts.iter().fold(0u64,|m,&x|m|1<<x))).collect::<Vec<_>>();
        let mut seen=HashSet::new();
        let mut first=String::new();
        en.run(|i,f|{
            let mut allowed=[(1u32<<14)-1;32];
            for &(cap,m)in &rules{
                let mut bits=0;for (i,&x)in f.iter().enumerate(){if m>>x&1!=0{bits|=1u32<<i}}
                if bits.count_ones()!=cap{continue}
                for j in 0..q.points.len(){if m>>j&1!=0{allowed[j]&=bits}}
            }
            let mut ub=vec![];
            for j in 0..q.points.len(){
                let w=allowed[j];
                let ys:Vec<_>=f.iter().enumerate().filter(|&(h,_)|w>>h&1!=0).map(|(_,v)|q.points[*v]).collect();
                let mut z=ys.clone();z.push(q.points[j]);
                if reduce(&z).len()>reduce(&ys).len(){continue}
                let m=ys.len()+1-reduce(&z).len();
                if m>0{ub.push((m,w,j))}
            }
            let mut best=0;
            for &(a,w,_)in &ub{for &(b,v,_)in &ub{
                best=best.max((a+b).min((w|v).count_ones()as usize));
            }}
            *hist.entry(best).or_insert(0)+=1;
            if best>=5{
                bad+=1;
                if bad<=3{first+=&format!("{} {:?} {:?}\n",i,f,ub)}
                seen.insert(f.iter().map(|&x|q.points[x]).collect::<Vec<_>>());
            }
            true
        });
        println!("id {} profiles {} types {:?} unresolved {}\n{}",id,en.canon,hist,bad,first);
    }
}
