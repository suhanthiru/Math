mod space;mod line484;mod solve;mod complete;mod general;
use general::*;
use std::io::{Read,Seek,SeekFrom};
fn main(){
    let q=setup(&annihilator(248),&[]);
    let mut en=Small::new(&q);
    let mut f=std::fs::File::open("projected248.txt").unwrap();
    f.seek(SeekFrom::End(-2048)).unwrap();
    let mut s=String::new();f.read_to_string(&mut s).unwrap();
    let mut last=s.lines().rev().nth(1).unwrap().split_whitespace().step_by(3).map(|x|q.index[x.parse::<usize>().unwrap()]).collect::<Vec<_>>();
    last.sort_unstable();assert_eq!(last.len(),14);
    let mut hist=[0u64;5];let mut idx=0;
    en.run(|j,p|{
        let mut t=p.to_vec();t.sort_unstable();if t==last{idx=j}
        
        let mut m=0;for &x in p{m=m.max(t.iter().filter(|&&a|a==x).count())}
        hist[m]+=1;
        true
    });
    println!("profile {}/{} hist {:?}",idx,en.canon,hist);
}
