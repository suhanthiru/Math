//! Count high-coset subsets under all profile inequalities in a line quotient.
//! Diagnostic counts only when a cutoff fires.
mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod residualcap;
use general::*;use space::*;
use std::collections::BTreeMap;
struct Cover{
    cap:Vec<u8>,inc:Vec<Vec<usize>>,support:Vec<u128>,group:Vec<Vec<u128>>,
    count:[u64;21],canon:[u64;21],nodes:u64,budget:u64,first:[u128;21],
}
fn act(mut m:u128,p:&[u128])->u128{
    let mut z=0;
    while m!=0{z|=p[m.trailing_zeros()as usize];m&=m-1}
    z
}
impl Cover{
    fn visit(&mut self,seen:u128,mut avail:u128,k:usize){
        self.nodes+=1;
        if self.nodes>self.budget{return}
        self.count[k]+=1;
        // The current set is a highest-bit prefix. A larger image of
        // that prefix stays larger even after adding smaller bits here.
        if self.group.iter().any(|p|act(seen,p)>seen){return}
        self.canon[k]+=1;
        if self.first[k]==0{self.first[k]=seen}
        if k>=20{return}
        while avail!=0{
            let i=127-avail.leading_zeros() as usize;
            avail^=1<<i;
            let mut v=avail;
            for &j in &self.inc[i]{
                assert!(self.cap[j]>0);
                self.cap[j]-=1;
                if self.cap[j]==0{v&=!self.support[j]}
            }
            self.visit(seen|(1<<i),v,k+1);
            if self.nodes>self.budget{return}
            for &j in &self.inc[i]{self.cap[j]+=1}
        }
    }
}
fn main(){
    for s in std::env::args().skip(1){
        let id=s.parse::<usize>().unwrap();
        let mut q=setup(&annihilator(id),&[210,240,241,363,400,409,467,468,477,484]);
        residualcap::condition(&mut q,false);
        assert!(q.lb<=20);
        let low=q.low();let mut h=vec![];let mut stats=BTreeMap::new();
        for i in 0..low.len(){
            if q.plb[i]>=q.lb{continue}
            *stats.entry((low[i],q.pid[i],q.lb-q.plb[i])).or_insert(0usize)+=1;
            if low[i]>1{h.push(i)}
        }
        println!("{} caps {:?}",id,stats);
        let n=h.len();assert!(n<128);
        let group=q.stab.iter().map(|p|h.iter().map(|&i|1u128<<h.iter().position(|&x|x==p[i]).unwrap()).collect()).collect();
        let mut cap=vec![];let mut support=vec![];let mut inc=vec![vec![];n];
        let mut counts=BTreeMap::new();
        for (c,v)in thin(&q,q.lb,3){
            let m=h.iter().enumerate().fold(0u128,|z,(j,x)|z|(((v.contains(x))as u128)<<j));
            if m.count_ones()as usize<=c{continue}
            *counts.entry(c).or_insert(0usize)+=1;
            for i in 0..n{if m>>i&1!=0{inc[i].push(cap.len())}}
            cap.push(c as u8);support.push(m)
        }
        println!("guards {:?}",counts);
        let mut t=Cover{cap,support,inc,group,count:[0;21],canon:[0;21],nodes:0,budget:5_000_000,first:[0;21]};
        t.visit(0,(1<<n)-1,0);
        println!("{} nodes {} cutoff {} canon {:?}",id,t.nodes,t.nodes>t.budget,t.canon)
    }
}
