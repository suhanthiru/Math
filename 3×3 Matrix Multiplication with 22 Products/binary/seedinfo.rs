mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod marked;mod residualcap;
use marked::*;
use space::*;
fn main(){
    let mut q=newq(273,&[]);
    let m=Mark::new(&q,&[488,491],21);
    let mut records=vec![];
    for (i,&s)in m.seeds.iter().enumerate(){
        let v=ones(s).map(|j|m.high[j]).collect::<Vec<_>>();
        let h=v.iter().filter(|&&k|q.pid[k]==491).count();
        let mut p=vec![273];p.extend(v.iter().map(|&k|q.points[k]));let w=reduce(&p);
        let pts=span(&w).into_iter().filter_map(|k|(q.index[k]!=usize::MAX).then_some(q.index[k])).collect::<std::collections::BTreeSet<_>>();
        let f=q.flats.iter().find(|f|f.pts.len()==pts.len()&&f.pts.iter().all(|x|pts.contains(x))).unwrap();
        let c=m.get(&q,i).unwrap();
        let raw=plan::combinations(c.low.len(),c.size)/c.group.len()as f64;
        println!("{} {} {} {} {} {} {} {} {} {:.2e} {:?}",i,v.len(),h,w.len(),f.id,f.lb,21-v.len()-f.lb,c.low.len(),c.group.len(),raw,p);
        records.push((f.id,f.lb))
    }
    residualcap::condition(&mut q,true);
}
