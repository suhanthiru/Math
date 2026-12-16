//! Evaluate untruncated capacities on deferred point-I profiles.
mod residualcap;mod contract;mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod mitm;mod marked;
use space::*;use marked::*;use mitm::*;
fn main(){
    let srcs=std::env::args().skip(1).collect::<Vec<_>>();
    let mut q=newq(273,&[]);residualcap::condition(&mut q,true);
    let m=Mark::new(&q,&[488,491],21);
    let mut sorted=std::collections::BTreeMap::<usize,Vec<(String,u64)>>::new();
    for src in srcs{let rows=std::fs::read_to_string(&src).unwrap();
        for l in rows.lines(){let data=l.split_whitespace().map(|x|x.parse::<u64>().unwrap()).collect::<Vec<_>>();
            sorted.entry(data[0]as usize).or_default().push((src.clone(),data[2]));
        }
    }
    for (id,mut rows)in sorted{
        rows.sort();
        let c=m.get(&q,id).unwrap();
        let (w,_)=c.order();
        for (src,z)in rows{
            let mut f=w.fixed.clone();for j in plan::bits(z){f.push(w.low[j])}
            let fail=q.flats.iter().find(|g|g.lb+f.iter().filter(|&&i|g.pts.binary_search(&i).is_ok()).count()>21);
            let a=f.iter().map(|&x|if rank(q.points[x])==1{q.points[x]}else{q.points[x]^273}).collect::<Vec<_>>();
            let mut gap=[0;22];let mut tg=vec![];
            for v in 1..512{
                if !parity(273&v){
                    let sum=a.iter().filter(|&&x|parity(v&x)).count();
                    assert!(sum>=3*rank(v));
                    if sum==3*rank(v){tg.push(v)}
                    gap[sum-3*rank(v)]+=1
                }
            }
            println!("{} {} {} fail {:?} gaps {:?} a {:?} tight {:?}",src,id,z,fail.map(|g|(g.id,g.lb)),&gap[..6],a,tg);
        }
    }
}
