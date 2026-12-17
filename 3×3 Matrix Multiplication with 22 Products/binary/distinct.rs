//! Distinct exterior factors, zero, one or two high cosets.
use crate::space::*;
use crate::plan::*;
use std::collections::BTreeMap;
pub fn cases(q:&Quotient)->Vec<Case>{
    assert!([478,480].contains(&q.id));
    let r=19;
    let min=q.low();
    let low=(0..127).filter(|&i|min[i]==1&&q.plb[i]<r).collect::<Vec<_>>();
    let high=(0..127).filter(|&i|min[i]>1&&q.plb[i]<r).collect::<Vec<_>>();
    let mut seeds=vec![vec![]];let mut all=vec![];
    let masks=thin(q,r,3).into_iter().map(|(c,p)|(mask(&low,&p),c,p)).collect::<Vec<_>>();
    for k in 0..=2{
        let mut nxt=vec![];let mut cnt=0;
        'seed:for s in seeds{
            let mut stab=vec![];
            for g in &q.stab{
                let mut v=s.iter().map(|&x|g[x]).collect::<Vec<usize>>();v.sort_unstable();
                if v<s{continue 'seed}
                if v==s{stab.push(g)}
            }
            let mut rows=BTreeMap::new();
            for (m,c,p)in &masks{
                let wt=s.iter().filter(|x|p.contains(x)).count();
                if wt>*c{continue 'seed}
                let b=(*c-wt)as u32;
                if m.count_ones()>b{
                    let u=rows.entry(*m).or_insert(b);*u=b.min(*u)
                }
            }
            if k<2{for &i in &high{if s.iter().all(|&j|i>j){let mut t=s.clone();t.push(i);nxt.push(t)}}}
            let blocked=rows.iter().filter(|&(_,&c)|c==0).fold(0u64,|v,(&m,_)|v|m);
            let allowed=bits(((1u64<<low.len())-1)&!blocked).collect::<Vec<_>>();
            if allowed.len()<r-k{continue}
            let mut small=BTreeMap::new();
            for (m,c)in rows{
                let z=allowed.iter().enumerate().fold(0u64,|s,(j,&i)|s|(((m>>i)&1)<<j));
                if z.count_ones()>c{
                    assert!(c!=0);let u=small.entry(z).or_insert(c);*u=c.min(*u)
                }
            }
            let low=allowed.iter().map(|&i|low[i]).collect::<Vec<_>>();
            let mut guards=small.into_iter().collect::<Vec<_>>();
            guards.sort_unstable_by_key(|&(v,c)|(100000*c/v.count_ones(),c,v));
            let mut group=stab.iter().map(|g|low.iter().map(|&x|1u64<<low.iter().position(|&y|y==g[x]).unwrap()).collect()).collect::<Vec<Vec<u64>>>();
            group.sort_unstable();group.dedup();
            let key=s.iter().fold(0u64,|v,&x|v*128+(x+1)as u64);
            if k<=1{println!("case {} high {:?} classes {:?} n {} group {}",all.len(),s.iter().map(|&x|q.points[x]).collect::<Vec<_>>(),s.iter().map(|&x|q.pid[x]).collect::<Vec<_>>(),low.len(),group.len())}
            all.push(Case{key,fixed:s,low:low.clone(),size:r-k,group,guards});cnt+=1
        }
        println!("high {} count {}",k,cnt);
        seeds=nxt
    }
    all
}

