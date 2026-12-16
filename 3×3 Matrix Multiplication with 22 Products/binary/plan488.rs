//! Separate high minimum rank points and double points. This is an exact
//! disjoint cover of the first-factor profiles when the checked caps hold.
#![allow(dead_code)]
use crate::space::*;
use std::collections::HashMap;
#[derive(Clone,Debug)]
pub struct Case{
    pub key:u64,
    pub fixed:Vec<usize>,  // positions in q.points
    pub low:Vec<usize>,    // remaining binary variables, in search order
    pub size:usize,        // prescribed number to select
    pub group:Vec<Vec<u64>>, // action on the remaining variables
    pub guards:Vec<(u64,u32)>, // exact constraints retained
}
pub fn bits(x:u64)->impl Iterator<Item=usize>{
    let mut y=x;std::iter::from_fn(move||{if y==0{return None}let j=y.trailing_zeros()as usize;y&=y-1;Some(j)})
}
#[inline]
pub fn act(m:u64,p:&[u64])->u64{bits(m).fold(0,|v,i|v|p[i])}
pub fn mask(a:&[usize],p:&[usize])->u64{
    a.iter().enumerate().fold(0u64,|x,(j,k)|x|((p.contains(k) as u64)<<j))
}
pub fn combinations(n:usize,t:usize)->f64{
    if t>n{return 0.0}
    (1..=t).fold(1.,|s,j|s*(n+1-j) as f64/j as f64)
}
include!("line478.rs");
pub fn cases(q:&Quotient)->Vec<Case>{
    if q.id==478{return line478(q)}
    let r=q.lb;let mut min=q.low();
    for i in 0..min.len(){if q.id==488&&q.pid[i]==466{min[i]=1}}
    assert!(q.flats.iter().all(|f|f.lb<=r));
    let low:Vec<usize>=(0..min.len()).filter(|&i|min[i]==1&&q.plb[i]<r).collect();
    let mut extra:Vec<_>=(0..min.len()).filter(|&i|min[i]>1&&q.plb[i]<r).collect();
    let h=extra.len();
    extra.extend(low.iter().copied().filter(|&i|q.plb[i]+1<r));
    let n=extra.len();
    assert!(low.len()<=63&&n<=63);
    assert!(extra.iter().enumerate().all(|(j,&i)|r-q.plb[i]==if j<h{1}else{2}));
    let fs=thin(q,r,3);
    let hh=(1u64<<h)-1;
    let all=(1u64<<n)-1;
    let mut masks=vec![];
    let mut conflict=vec![0u64;n];
    for (c,p) in fs{
        let m=mask(&extra,&p);let l=mask(&low,&p);
        masks.push((m,l,c));
        if c<4{
            for i in bits(m){for j in bits(m){if i!=j && 2+(i>=h)as usize+(j>=h)as usize>c{conflict[i]|=1<<j}}}
        }
    }
    let group:Vec<Vec<u64>>=q.stab.iter().map(|p|extra.iter().map(|&v|1u64<<extra.iter().position(|&x|x==p[v]).unwrap()).collect()).collect();
    let mut stack=vec![(0u64,all)];let mut buckets=vec![];
    'st:while let Some((m,mut avail))=stack.pop(){
        let wt=(m.count_ones()+(m&!hh).count_ones())as usize;if wt>r{continue}
        // Generate every independent seed. Canonicality is a test of the
        // actual seed, without discarding its strict extensions.
        while avail!=0{
            let i=avail.trailing_zeros()as usize;avail&=avail-1;
            stack.push((m|1<<i,avail&!conflict[i]))
        }
        let mut stab=vec![];
        for (i,g) in group.iter().enumerate(){
            let y=act(m,g);
            if y<m{continue 'st}
            if y==m{stab.push(i)}
        }
        let mut allowed=(1u64<<low.len())-1;
        let mut fixed=vec![];
        for i in bits(m){
            fixed.push(extra[i]);
            if i>=h{
                fixed.push(extra[i]);allowed&=!(1<<low.iter().position(|&x|x==extra[i]).unwrap())
            }
        }
        let mut gg=vec![];
        for &(flag,k,c) in &masks{
            let t=flag&m;let z=(t.count_ones()+(t&!hh).count_ones()) as usize;
            if z>c{continue 'st}
            if z==c{allowed&=!k}
            else{gg.push((k,c-z))}
        }
        let left=r-wt;
        if (allowed.count_ones()as usize)<left{continue}
        let mut seen=HashMap::new();
        for (mask,c) in gg{
            if left>(allowed&!mask).count_ones()as usize+c{continue 'st}
            let mask=allowed&mask;
            if c<left&&mask.count_ones()>c as u32{
                let v=seen.entry(mask).or_insert(c);*v=c.min(*v);
            }
        }
        // A retained inequality can break the stabilizer if duplicates were
        // dropped in thin(). Saturation used here is invariant: every
        // discarded saturated row lies inside a retained saturated row.
        let low0:Vec<_>=bits(allowed).map(|i|low[i]).collect();
        let mut group0=vec![];
        for &j in &stab{
            let g=&q.stab[j];
            let perm:Vec<u64>=low0.iter().map(|&v|1u64<<low0.iter().position(|&x|x==g[v]).unwrap()).collect();
            group0.push(perm);
        }
        let mut guards=vec![];
        for (v,c)in seen{
            let mut k=0;for (j,i) in bits(allowed).enumerate(){k|=((v>>i)&1)<<j}
            guards.push((k,c as u32));
        }
        guards.sort_unstable_by_key(|&(v,c)|(100000*c/v.count_ones(),c,v));
        group0.sort_unstable();group0.dedup();
        buckets.push(Case{key:m,fixed,low:low0,size:left,group:group0,guards})
    }
    buckets.sort_unstable_by_key(|b|b.key);
    buckets
}
pub fn orbits(c:&Case)->Vec<u64>{
    let mut rest=(1u64<<c.low.len())-1;
    let mut rows=vec![];
    while rest!=0{
        let i=rest.trailing_zeros()as usize;
        let m=c.group.iter().fold(0u64,|z,g|z|g[i]);
        assert_eq!(rest&m,m);rest^=m;rows.push(m)
    }
    rows.sort_unstable_by_key(|m|(m.count_ones(),*m));rows
}
pub fn permute(c:&Case,idx:&[usize])->Case{
    assert_eq!(idx.len(),c.low.len());
    let pos:Vec<_>=(0..idx.len()).map(|i|1u64<<idx.iter().position(|&j|i==j).unwrap()).collect();
    let group=c.group.iter().map(|v|idx.iter().map(|&j|pos[v[j].trailing_zeros()as usize]).collect()).collect();
    let guards=c.guards.iter().map(|&(m,t)|(act(m,&pos),t)).collect();
    Case{key:c.key,fixed:c.fixed.clone(),low:idx.iter().map(|&j|c.low[j]).collect(),size:c.size,group,guards}
}
impl Case{
    pub fn order(&self)->(Case,usize){
        let n=self.low.len();
        let mut degree=vec![0u64;n];
        for &(m,c) in &self.guards{
            if c<=5{for i in bits(m){degree[i]+=(m.count_ones()as u64*384/c as u64).pow(2)/6u64.pow(c)}}
        }
        let mut oo=orbits(self);
        oo.sort_by_key(|&m|std::cmp::Reverse((bits(m).map(|i|degree[i]).sum::<u64>()/m.count_ones() as u64,std::cmp::Reverse(m.count_ones()),m)));
        let mut front=0;
        for &o in &oo{
            let f=front|o;
            if f.count_ones()as usize<=21.min(n.saturating_sub(12)){front=f}
        }
        let mut p:Vec<_>=(0..n).collect();
        p.sort_by_key(|&i|(front>>i&1,degree[i],i));
        (permute(self,&p),front.count_ones()as usize)
    }
    pub fn full(&self,m:u64)->Vec<usize>{
        assert_eq!(m.count_ones() as usize,self.size);
        let mut v=self.fixed.clone();for i in bits(m){v.push(self.low[i])}
        v
    }
}
pub fn report(q:&Quotient){
    let sets=cases(q);let mut raw=0.;
    println!("class {} r{} cases {}",q.id,q.lb,sets.len());
    for (i,c) in sets.iter().enumerate(){
        let x=combinations(c.low.len(),c.size)/c.group.len()as f64;raw+=x;
        if x>=1.0e9_f64||sets.len()<=5{
            let o=orbits(c);let(_,f)=c.order();
            let hist:Vec<_>=o.iter().map(|v|v.count_ones()).collect();
            println!("{} {:x} {} of {} group {} raw {:.3e} guards {} orbits {:?} front {}",i,c.key,c.size,c.low.len(),c.group.len(),x,c.guards.len(),&hist[..hist.len().min(10)],f)
        }
    }
    println!("raw {:.3e}",raw)
}
