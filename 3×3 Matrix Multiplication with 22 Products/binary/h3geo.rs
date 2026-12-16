//! Symmetry and quotient capacity screen for three high cosets modulo e00.
//! These are necessary conditions for a point quotient with equality in the
//! missing-point bound. No search for low factors or reconstruction here.
mod space;mod line484;mod solve;mod complete;mod general;
use space::*;
use std::collections::BTreeMap;
use std::io::Write;
fn main(){
    let mut args=std::env::args().skip(1);
    let name=args.next().unwrap();
    let q=general::setup(&[1],&[210,240,241,363,400,409,467,477,468,484]);
    let mr=q.low();
    let high:Vec<usize>=(0..255).filter(|&i|mr[i]>1&&q.plb[i]<=20&&q.pid[i]!=479).collect();
    let mut types=BTreeMap::new();
    for &p in &high{*types.entry(q.pid[p]).or_insert(0)+=1;assert!([481,482,483].contains(&q.pid[p]))}
    println!("high {:?} stab {}",types,q.stab.len());
    let mut pair=vec![[0usize;256];256];
    let mut triple=vec![vec![[true;256];256];256];let mut lo=0;
    for f in &q.flats{
        if f.lb<=18{continue}
        let a=f.pts.iter().copied().filter(|&p|high.contains(&p)).collect::<Vec<_>>();
        if f.lb>=19{
            for &p in &a{for &r in &a{for &s in &a{
                triple[p][r][s]=false
            }}}
        }
        if f.pts.len()==3{
            for &p in &a{for &r in &a{if p!=r{pair[p][r]=f.id}}}
        }
        if f.lb>=20{
            lo+=1;
            for &p in &a{for &r in &a{for s in 0..256{
                triple[p][r][s]=false;triple[s][p][r]=false;triple[p][s][r]=false
            }}}
        }
    }
    let mut data=std::fs::File::create(name).unwrap();
    let mut h=BTreeMap::new();let mut v=0usize;
    for &p in &high{for &r in &high{
        if r<=p{continue}
        'cand:for &s in &high{
            if s<=r||!triple[p][r][s]{continue}
            let key=[p,r,s];let mut stab=0;
            for g in &q.stab{
                let mut y=[g[p],g[r],g[s]];y.sort();
                if y<key{continue 'cand}
                if y==key{stab+=1}
            }
            let mut labels=key.map(|k|q.pid[k]);labels.sort();
            let val=h.entry(labels).or_insert([0,0]);
            val[0]+=1;val[1]+=q.stab.len()/stab;v+=1;
            writeln!(data,"{} {} {} {} {} {} {} {} {} {}",q.points[p],q.points[r],q.points[s],q.pid[p],q.pid[r],q.pid[s],
                pair[p][r],pair[r][s],pair[p][s],q.stab.len()/stab).unwrap();
        }
    }}
    println!("caps {} total {} hist {:?}",lo,v,h)
}
