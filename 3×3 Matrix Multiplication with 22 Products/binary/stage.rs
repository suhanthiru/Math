mod space;
mod line484;
mod solve;
use solve::*;
use std::collections::BTreeMap;
fn main(){
    let start=std::time::Instant::now();
    let a=Root::new();
    println!("{} orbits {:?}",a.pairs.len(),start.elapsed());
    let path=std::env::args().nth(1).unwrap();
    let mut nc=0usize;let mut n=0usize;let mut out=vec![];
    let mut tstat=BTreeMap::new();let mut hist=BTreeMap::new();
    each_bin(&path,|m|{
        let (t,s)=a.stat(m);
        let (i,z)=a.select(m,t,s,&mut out);
        assert!(i<46);
        n+=1;nc+=z as usize;
        *tstat.entry(t.count_ones()).or_insert(0usize)+=1;
        *hist.entry(if z<10 {z}else{z.next_power_of_two()}).or_insert(0usize)+=1;
        true
    });
    println!("profiles {} children {} {:?}\ntight {:?}\nmin {:?}",n,nc,start.elapsed(),tstat,hist)
}
