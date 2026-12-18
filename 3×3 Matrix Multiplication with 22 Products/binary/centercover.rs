//! Cross-check the seed and line bucket boundaries of the invertible-centre exclusion.
#![allow(dead_code)]
mod residualcap;mod space;mod line484;mod solve;mod complete;mod general;mod plan;mod marked;
use marked::*;use general::*;
fn main(){
    let mut q=newq(273,&[]);
    assert_eq!((q.lb,q.id,q.points.len(),q.stab.len()),(21,494,255,336));
    let mr=q.low();
    let mut hist=std::collections::BTreeMap::new();
    for i in 0..255{
        let s=(q.pid[i],mr[i],q.lb-q.plb[i]);
        if mr[i]>1&&q.plb[i]<21{assert!([488,491].contains(&q.pid[i]))}
        *hist.entry(s).or_insert(0)+=1;
    }
    println!("points {:?}",hist);
    let a=Mark::new(&q,&[488,491],21);
    assert_eq!((a.low.len(),a.high.len(),a.seeds.len()),(49,108,97));
    let p=q.pid.clone();
    residualcap::condition(&mut q,true);
    let b=Mark::new(&q,&[488,491],21);
    assert!(a.seeds==b.seeds&&a.low==b.low&&a.high==b.high);
    for (j,&m)in a.seeds.iter().enumerate(){
        let t=ones(m).filter(|&i|p[a.high[i]]==491).count();
        let k=m.count_ones()as usize;
        if k<=3{assert_eq!(t==0,matches!(j,0|1|3..=9|16..=29))}
        println!("seed {} {} {} {}",j,m,k,t)
    }
    for (j,(labels,row))in [(&[409usize,400,241][..],false),(&[409usize,400,241,467,477,468][..],true)].into_iter().enumerate(){
        let mut y=setup(&annihilator(491),labels);
        if row{residualcap::condition(&mut y,false);}
        assert_eq!(y.lb,20);
        let r=y.low();
        let mut hist=std::collections::BTreeMap::new();
        for i in 0..y.points.len(){*hist.entry((r[i],y.lb-y.plb[i])).or_insert(0)+=1}
        println!("caps {} {:?}",j,hist);
        let c=plan::cases(&y);
        if row{assert_eq!(c.len(),10)}
        assert!(c[0].key==0&&c[0].fixed.is_empty());
        for (h,s)in c.iter().enumerate(){println!("bucket {} {} {} {} {}",j,h,s.key,s.fixed.len(),s.low.len())}
    }
}
