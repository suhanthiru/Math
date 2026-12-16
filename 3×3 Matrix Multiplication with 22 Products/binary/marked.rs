//! Profiles of the first-mode quotient by the repeated point a. Generate
//! all subsets in the high cosets over a chosen set of admissible classes.
//! The distinctness assumption is a separate hypothesis; it is automatic
//! for invertible a in the W problem after the two saturation replays.
#![allow(dead_code)]
use crate::{space::*,plan::*,general::*};
use std::collections::{BTreeMap,HashMap};
pub type Seed=u128;
pub fn ones(mut x:Seed)->impl Iterator<Item=usize>{
    std::iter::from_fn(move||if x==0{None}else{let i=x.trailing_zeros()as usize;x&=x-1;Some(i)})
}
pub fn perm(x:Seed,g:&[Seed])->Seed{ones(x).fold(0,|v,i|v|g[i])}
#[derive(Debug)]
pub struct Mark{
    pub n:usize,pub low:Vec<usize>,pub high:Vec<usize>,pub caps:Vec<(u64,Seed,u32)>,
    pub group:Vec<Vec<Seed>>,pub seeds:Vec<Seed>,
}
impl Mark{
    pub fn new(q:&Quotient,allowed:&[usize],max:usize)->Self{
        assert_eq!(q.points.len(),255);assert_eq!(q.lb,21);
        let labels=q.low();
        let low:Vec<_>=(0..255).filter(|&i|labels[i]==1&&q.plb[i]<21).collect();
        let high:Vec<_>=(0..255).filter(|&i|labels[i]>1&&q.plb[i]<21&&allowed.contains(&q.pid[i])).collect();
        let n=high.len();assert!(low.len()<=63&&n<128);
        let mut lh=[0u64;256];let mut hh=[0u128;256];
        for (i,&v) in low.iter().enumerate(){lh[v]=1<<i}
        for (i,&v) in high.iter().enumerate(){hh[v]=1<<i}
        let group=q.stab.iter().map(|g|high.iter().map(|&i|{let p=hh[g[i]];assert!(p>0);p}).collect()).collect::<Vec<Vec<Seed>>>();
        let mut caps=vec![];let mut check=vec![];
        let mut adj=vec![(1u128<<n)-1;n];
        for f in &q.flats{
            let c=(21-f.lb)as u32;
            if c>=21||c as usize>=f.pts.len(){continue}
            let mut a=0;let mut b=0u128;
            for &x in &f.pts{a|=lh[x];b|=hh[x]}
            if a.count_ones()+b.count_ones()<=c{continue}
            caps.push((a,b,c));
            if b.count_ones()>c{
                if c==1{for i in ones(b){adj[i]&=!b}}
                else{check.push((b,c))}
            }
        }
        let mut seeds=vec![];
        let mut stack=vec![(0u128,(1u128<<n)-1)];
        'next:while let Some((s,mut a))=stack.pop(){
            if (s.count_ones()as usize)<max{
                while a!=0{
                    let j=a.trailing_zeros()as usize;a&=a-1;
                    stack.push((s|1<<j,a&adj[j]));
                }
            }
            for g in &group{if perm(s,g)<s{continue 'next}}
            if check.iter().any(|&(m,c)|(m&s).count_ones()>c){continue}
            seeds.push(s)
        }
        seeds.sort_unstable_by_key(|&s|(s.count_ones(),s));
        Mark{n,low,high,caps,group,seeds}
    }
    pub fn get(&self,q:&Quotient,j:usize)->Option<Case>{
        let s=self.seeds[j];let mut live=(1u64<<self.low.len())-1;
        let fixed=ones(s).map(|i|self.high[i]).collect::<Vec<_>>();
        let size=21-fixed.len();
        for &(m,h,r)in &self.caps{
            let k=(s&h).count_ones();
            if k>r{return None}
            if k==r{live&=!m}
        }
        if (live.count_ones()as usize)<size{return None}
        let low:Vec<_>=bits(live).map(|i|self.low[i]).collect();
        let mut rows=HashMap::new();
        for &(m,h,r)in &self.caps{
            let c=r-(s&h).count_ones();let v=m&live;
            if c>=size as u32||v.count_ones()<=c{continue}
            if c+(live&!v).count_ones()<size as u32{return None}
            let a=rows.entry(v).or_insert(c);*a=c.min(*a);
        }
        let mut guards=vec![];
        for (m,c)in rows{
            let v=if live==(1u64<<self.low.len())-1{m}else{
                bits(live).enumerate().fold(0u64,|x,(i,j)|x|((m>>j&1)<<i))};
            guards.push((v,c))
        }
        guards.sort_unstable_by_key(|&(v,c)|(100000*c/v.count_ones(),c,v));
        let mut group:Vec<Vec<u64>>=self.group.iter().enumerate().filter(|(_,g)|perm(s,g)==s).map(|(i,_)|{
            let g=&q.stab[i];
            low.iter().map(|&v|1u64<<low.iter().position(|&x|x==g[v]).unwrap()).collect()
        }).collect();
        group.sort_unstable();group.dedup();
        Some(Case{key:j as u64,fixed,low,group,guards,size})
    }
}
pub fn stats(q:&Quotient,v:&Mark,max:usize){
    let mut by_size=BTreeMap::new();
    for &s in &v.seeds{*by_size.entry(s.count_ones()).or_insert(0)+=1}
    println!("low {} high {} caps {} seeds {} by count {:?}",v.low.len(),v.high.len(),v.caps.len(),v.seeds.len(),by_size);
    let mut sizes=BTreeMap::new();
    for j in 0..v.seeds.len().min(max){
        if let Some(c)=v.get(q,j){
            let k=c.fixed.len();
            let e=sizes.entry(k).or_insert((0,0,0,0.0));
            e.0+=1;e.1+=c.low.len();e.2+=c.guards.len();e.3+=combinations(c.low.len(),c.size)/c.group.len()as f64;
            if j<18{
                let (_,f)=c.order();
                let o:Vec<_>=orbits(&c).iter().map(|x|x.count_ones()).collect();
                println!("{} {:x} H {} {} low {}, group {} front {} orbits {:?} guards {}",j,v.seeds[j],k,c.size,c.low.len(),c.group.len(),f,&o[..o.len().min(10)],c.guards.len())
            }
        }
    }
    println!("sizes {:?}",sizes)
}
pub fn newq(a:usize,extra:&[usize])->Quotient{
    let mut p=vec![210,240,241,363,400,409,467,477,484];p.extend_from_slice(extra);
    setup(&[a],&p)
}

