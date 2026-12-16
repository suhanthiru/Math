//! Estimate projection work when many high cosets are available. The
//! reported sets include only one copy of each selected high coset.
//! This is a pilot and does not prove nonexistence.
mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod marked;
use general::*;use marked::*;
use std::collections::BTreeMap;
fn test(id:usize,max:usize){
    let start=std::time::Instant::now();
    let promoted=[210,240,241,363,400,409,467,477,484];
    let q=setup(&annihilator(id),&promoted);
    let cost=q.lb;
    let labels=q.low();
    let low:Vec<_>=(0..labels.len()).filter(|&i|labels[i]==1&&q.plb[i]<cost).collect();
    let high:Vec<_>=(0..labels.len()).filter(|&i|labels[i]>1&&q.plb[i]<cost).collect();
    let n=high.len();let mut hh=[0u128;256];assert!(n<128);
    for (i,&v) in high.iter().enumerate(){hh[v]=1<<i}
    let mut guards=vec![];let mut adj=vec![(1u128<<n)-1;n];let mut hist=BTreeMap::new();
    for f in &q.flats{
        let c=(cost-f.lb)as u32;
        if c as usize>=f.pts.len(){continue}
        let mut m=0;for &x in &f.pts{m|=hh[x]}
        if m.count_ones()<=c{continue}
        *hist.entry(c).or_insert(0usize)+=1;
        if c==1{for i in ones(m){adj[i]&=!m}}
        else{guards.push((m,c))}
    }
    guards.sort_unstable_by_key(|&(m,c)|(10000*c/m.count_ones(),c));
    println!("id {} n={} low={} H constraints {:?} adj {}..{} {:?}",id,n,low.len(),hist,adj.iter().map(|x|x.count_ones()).min().unwrap(),adj.iter().map(|x|x.count_ones()).max().unwrap(),start.elapsed());
    let group=q.stab.iter().map(|g|high.iter().map(|&i|hh[g[i]]).collect()).collect::<Vec<Vec<u128>>>();
    let mut stack=vec![(0u128,(1u128<<n)-1)];let mut visited=0;let mut passed=0;
    let mut counts=[0usize;22];
    'next:while let Some((s,mut cand))=stack.pop(){
        visited+=1;if visited>max{break}
        let n=s.count_ones()as usize;
        if n>cost{continue}
        if n>2&&guards.iter().take(90).any(|&(m,c)|(s&m).count_ones()>c){continue}
        while cand!=0{
            let j=cand.trailing_zeros()as usize;cand&=cand-1;
            stack.push((s|1<<j,cand&adj[j]));
        }
        for g in &group{if perm(s,g)<s{continue 'next}}
        if guards.iter().any(|&(m,c)|(s&m).count_ones()>c){continue}
        counts[n]+=1;passed+=1
    }
    println!("{} visited {} passed {} dist {:?} complete {} time {:?}",id,visited,passed,counts,visited<=max,start.elapsed());
}
fn main(){for id in std::env::args().skip(1){test(id.parse().unwrap(),2000000)}}
