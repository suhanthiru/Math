mod space;
use space::*;
use std::collections::BTreeMap;
fn main(){
 let a:Vec<usize>=std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
 let q=quotient(&a);
 let r=q.lb;
 let mut options=vec![];
 for (i,&p) in q.plb.iter().enumerate(){for _ in 0..r-p{options.push(i)}}
 assert!(options.len()<=64);
 let mut constraints=vec![];
 for f in &q.flats{
    let mask=options.iter().enumerate().map(|(j,&x)|((f.pts.contains(&x)) as u64)<<j).sum::<u64>();
    let cap=(r-f.lb) as u32;
    if mask.count_ones()>cap {constraints.push((mask,cap,f.id))}
 }
 constraints.sort_by_key(|&(v,c,_)|(2000*c/v.count_ones(),c));
 println!("options {} constraints {}",options.len(),constraints.len());
 let mut trials=vec![0usize;constraints.len()+1];let mut rng=923143423343463u64;
 let mut hist=BTreeMap::new();
 let mut reps=vec![];
 for _ in 0..5_000_000{
    let mut s=0u64;
    while s.count_ones()<r as u32{rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;s|=1<<((rng as u128*options.len() as u128)>>64)}
    if let Some(i)=constraints.iter().position(|&(v,c,_)|(v&s).count_ones()>c){
        trials[i]+=1;
        *hist.entry(constraints[i].2).or_insert(0usize)+=1;
    }else{trials[constraints.len()]+=1;if reps.len()<2{reps.push(s)}}
 }
 let mut vs:Vec<_>=hist.into_iter().collect();vs.sort_by_key(|t|-(t.1 as i64));
 println!("hit {} reps {:?} classes {:?}",trials.last().unwrap(),reps,&vs[..vs.len().min(15)]);
 let mut live=5_000_000;
 for (i,&n) in trials.iter().enumerate(){
    live-=n;
    if [9,49,99,249,499,999,1999,4999].contains(&i) || i+2==trials.len(){println!("{} {} {:?}",i+1,live,constraints[i]);}
 }
}
