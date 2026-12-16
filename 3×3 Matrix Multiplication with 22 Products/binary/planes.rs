//! Explore restrictions of rank-saturating binary three-spaces.
//! Counts here are diagnostic only. A coplanar triple is not being excluded.
mod space; mod atlas;
use space::*;
use std::collections::{BTreeSet,BTreeMap};
fn main(){
    let models=atlas::atlas();
    let extra=[210,240,241,363,375,399,400,403,405,409,409,452,467,477,484];
    let lb=|id:usize|models[id].rank+extra.iter().filter(|&&j|j==id).count();
    for m in &models{
        if m.dim!=6{continue}
        let mut r=[0;4];let mut hi=[0;8];let mut low=[0;8];let mut types=BTreeSet::new();
        let s:Vec<_>=(1..512).filter(|&i|m.proj[i]==0).collect();
        for &i in &s{r[rank(i)]+=1}
        let minrank:Vec<_>=(1..64).map(|i|(1..512).filter(|&x|m.proj[x]==i).map(rank).min().unwrap()).collect();
        for (idx,&h)in minrank.iter().enumerate(){
            let p=&m.edges[1+idx];let cap=lb(m.id).checked_sub(lb(p.id)).unwrap();
            (if h==1{&mut low}else{&mut hi})[cap]+=1;
        }
        let a=&models[495];
        for &i in &s{let p=&a.edges[a.proj[i]];for &j in &s{
            if i<j&&j<(i^j){types.insert(models[p.id].edges[p.to[a.proj[j]]].id);}
        }}
        println!("{} r{} points {}{}{} L {} {} {} {} H {} {} {} lines {:?}",m.id,lb(m.id),r[1],r[2],r[3],low[1],low[2],low[3],low[4],hi[1],hi[2],hi[3],types)
    }
    for i in [1,17,273]{
        let a=&models[495];let p=&a.edges[a.proj[i]];let b=&models[p.id];
        let mut hist=BTreeMap::new();
        let minrank:Vec<_>=(0..256).map(|j|(0..512).filter(|&x|b.proj[x]==j).map(rank).min().unwrap()).collect();
        for j in 1..256{
            let q=&b.edges[j];if lb(q.id)>20{continue}
            for k in j+1..256{
                let t=&b.edges[k];if lb(t.id)>20{continue}
                let id=models[q.id].edges[q.to[k]].id;
                if lb(id)>19{continue}
                let mut v=[(minrank[j],q.id),(minrank[k],t.id)];v.sort();
                *hist.entry((v[0].0+v[1].0,lb(id),id,v[0].1,v[1].1)).or_insert(0)+=1
            }
        }
        println!("Pairs at {}",i);
        for (k,n)in hist{println!("{} {} {} {} {} {} {}",i,k.0,k.1,k.2,k.3,k.4,n)}
    }
}
