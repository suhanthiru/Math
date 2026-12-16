mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod residualcap;
use general::*;
use std::collections::BTreeMap;
fn main(){
    for z in std::env::args().skip(1){
        let id=z.parse::<usize>().unwrap();
        let mut q=setup(&annihilator(id),&[210,240,241,363,400,409,467,477,484]);
        let v=q.low();
        let h=residualcap::condition(&mut q,false);
        let mut caps=BTreeMap::new();
        for j in 0..v.len(){if q.plb[j]<q.lb{*caps.entry((v[j],q.lb-q.plb[j])).or_insert(0)+=1}}
        let r=space::thin(&q,q.lb,3).len();
        let alive:usize=caps.values().sum();
        println!("id {} r{} group {} free {} {:?} guards {} adj {}",id,q.lb,q.stab.len(),alive,caps,r,h.len());
        if v.iter().enumerate().all(|(j,&r)|q.plb[j]+if r==1{2}else{1}>=q.lb)&&caps.iter().filter(|&(&(v,k),_)|v!=1||k==2).map(|(_,x)|x).sum::<usize>()<=30{
            let c=plan::cases(&q);
            let raw:f64=c.iter().map(|s|plan::combinations(s.low.len(),s.size)/s.group.len()as f64).sum();
            println!("n={} initial {:.2e}", c.len(),raw);
        }
    }
}
