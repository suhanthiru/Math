//! Pilot projections through the repeated center a. No inference of
//! nonexistence is based on random sampling or provisional promotions.
mod space;
mod line484;mod solve;mod complete;mod general;
use space::*;
use std::collections::BTreeMap;
fn pilot(q:&Quotient,low:&[usize],h:&[usize],trials:u64){
    let mut fix=[false;256];for &p in h{fix[p]=true}
    let mut lut=[0u64;256];for (i,&p)in low.iter().enumerate(){lut[p]=1<<i}
    let mut cons=vec![];
    for f in &q.flats{
        let k=f.pts.iter().filter(|&&x|fix[x]).count();
        if k+f.lb>21{return}
        let cap=(21-f.lb-k)as u32;
        let z=f.pts.iter().fold(0u64,|v,&x|v|lut[x]);
        if cap<z.count_ones(){cons.push((z,cap,f.id))}
    }
    cons.sort_unstable_by_key(|&(z,c,_)|(10000*c/z.count_ones(),c,z));
    let n=low.len();let need=21-h.len();
    let mut rng=39163782198u64;
    let mut hits=0;let mut first=[0;5];
    for _ in 0..trials{
        let mut s=0u64;
        while s.count_ones()<need as u32{
            rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;
            s|=1u64<<((rng as u128*n as u128)>>64)
        }
        if let Some(j)=cons.iter().position(|&(z,c,_)|(z&s).count_ones()>c){
            first[(j>=30)as usize+(j>=120)as usize+(j>=500)as usize+(j>=3000)as usize]+=1;
        }else{hits+=1}
    }
    let group=q.stab.iter().filter(|g|h.iter().all(|&v|h.contains(&g[v]))).count();
    let est=(1..=need).fold(1.,|s,j|s*(n+1-j)as f64/j as f64)/group as f64;
    println!("H {:?} stab {} cons {} hits {} of {} cuts {:?} raw {:.2e} est {:.2e}",h,group,cons.len(),hits,trials,first,est,est*hits as f64/trials as f64);
}
fn main(){
    let a:Vec<usize>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();
    let q=general::setup(&[a[0]],&a[2..]);
    let r=q.low();let low:Vec<_>=(0..255).filter(|&i|r[i]==1&&q.plb[i]<21).collect();
    let hi:Vec<_>=(0..255).filter(|&i|r[i]>1&&q.plb[i]<21).collect();
    let mut ct=BTreeMap::new();for &p in &hi{*ct.entry(q.pid[p]).or_insert(0)+=1}
    println!("pilot a{} low {} high {} H labels {:?}",a[0],low.len(),hi.len(),ct);
    let mut c=vec![[false;256];256];let mut index=vec![[0usize;256];256];
    for f in &q.flats{if f.pts.len()==3{for &p in &f.pts{for &t in &f.pts{c[p][t]=f.lb<=19;index[p][t]=f.id}}}}
    let mut pairs=BTreeMap::new();let mut deg=BTreeMap::new();let mut reps=vec![];
    for &v in &hi{
        if q.stab.iter().any(|g|g[v]<v){continue}
        reps.push(v);
        let (x,y)=(low.iter().filter(|&&t|c[v][t]).count(),hi.iter().filter(|&&t|c[v][t]&&v!=t).count());
        *deg.entry((q.pid[v],x,y)).or_insert(0)+=1;
        for &i in &hi{if i!=v&&c[v][i]{*pairs.entry((q.pid[v],q.pid[i],index[v][i])).or_insert(0)+=1}}
    }
    println!("degrees {:?} pairs {:?}",deg,pairs);
    if a[1]==0{return}
    pilot(&q,&low,&[],a[1]as u64);
    for &v in &reps{
        pilot(&q,&low,&[v],a[1]as u64);
        let mut others=BTreeMap::new();
        for &u in &hi{if v!=u&&c[v][u]{others.insert(index[v][u],u);}}
        for (&id,&u) in &others{println!("pair id {}",id);pilot(&q,&low,&[v,u],a[1]as u64)}
    }
}
