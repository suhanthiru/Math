//! A length-18 binary quotient by a two-dimensional subspace.
//! Five suppressed terms must have multiplicities (2,2,1). Each of the
//! two slices with three active suppressed terms has rank exactly three.
mod space;
include!("fiber_core.rs");
use std::collections::{HashMap,BTreeSet,BTreeMap};
fn basis3(mut a:M)->Option<([usize;8],[usize;8])>{
    let orig=a;
    // Maintain the images of the seven possible basis combinations.
    let mut cols=[0usize;8];let mut rows=[0usize;3];let mut used=1;
    for j in 0..9{
        let x=(a&511)as usize;a>>=9;
        if x==0{continue}
        let mut k=0;while k<used&&cols[k]!=x{k+=1}
        if k==used{
            if used==8{return None}
            for i in 0..used{cols[i+used]=cols[i]^x}
            used*=2
        }
        for t in 0..3{rows[t]|=(k>>t&1)<<j}
    }
    assert_eq!(used,8,"point bound failed");
    let mut right=[0;8];let mut m=0;
    for t in 0..3{
        m^=atom(cols[1<<t],rows[t]);
        for i in 0..1<<t{right[i|(1<<t)]=right[i]^rows[t]}
    }
    assert_eq!(orig,m);Some((cols,right))
}
type Options=HashMap<Pair,Vec<(usize,M)>>;
fn enumerate(s:&[Term],f:usize,stats:&mut [usize;5])->Options{
    let mut a=residual(s,f);let ps:Vec<_>=s.iter().map(|&[_,v,w]|atom(v,w)).collect();
    let mut choices=Options::new();
    for i in 0..1usize<<ps.len(){
        if i>0{a^=ps[i.trailing_zeros()as usize]}
        let Some((columns,rows))=basis3(a)else{continue};
        stats[1]+=1;
        for x in 1..8{for y in 1..8{
            if !parity(x&y){continue}
            let b=columns[x];let c=rows[y];
            let t=a^atom(b,c);assert!(ranktwo(t));
            choices.entry((b,c)).or_default().push((i^(i>>1),t))
        }}
    }
    choices
}
fn run(line:&[usize],s:&[Term],stats:&mut [usize;5],all:&mut BTreeSet<Vec<u8>>,hist:&mut BTreeMap<usize,usize>){
    assert_eq!(s.len(),18);
    assert!(s.iter().all(|t|t[0]>0&&!line.contains(&t[0])));
    for f in 1..512{if line.iter().all(|&x|!parity(f&x)){assert_eq!(residual(s,f),0)}}
    stats[0]+=1;
    let active=(0..3).map(|i|enumerate(s,bitdual(line[(i+1)%3],line[i]),stats)).collect::<Vec<_>>();
    for r in 0..3{
        let i=(r+1)%3;let j=(r+2)%3;
        let a=line[i];let b=line[j];
        for (&(u,v),first)in &active[j]{
            let Some(second)=active[i].get(&(u,v))else{continue};
            for &(k,x)in first{for &(l,y)in second{
                stats[2]+=1;
                let mut t=s.to_vec();t.push([a^b,u,v]);
                for q in 0..18{t[q][0]^=a*(k>>q&1)^b*(l>>q&1)}
                for ((c,d),(e,f))in splits(x){for ((g,h),(w,z))in splits(y){
                    t.truncate(19);t.extend([[a,c,d],[a,e,f],[b,g,h],[b,w,z]]);
                    validate(&t);stats[3]+=1;
                    if has_w(&t){println!("binary W {:?}",t);stats[4]+=1}
                    let mut p=t.clone();p.sort_unstable();
                    let bytes=p.iter().flatten().flat_map(|&x|(x as u16).to_le_bytes()).collect();
                    if all.insert(bytes){*hist.entry(line[r]).or_insert(0)+=1}
                }}
            }}
        }
    }
}
fn main(){
    let args:Vec<_>=std::env::args().skip(1).collect();
    let p=args[0].parse::<usize>().unwrap();let q=args[1].parse::<usize>().unwrap();
    assert!(p>0&&q>0&&p!=q);
    let mut stats=[0;5];let mut all=BTreeSet::new();let mut hist=BTreeMap::new();
    let n=args.get(4).map(|x|x.parse().unwrap()).unwrap_or(usize::MAX);
    for row in std::fs::read_to_string(&args[2]).unwrap().lines().take(n){
        let v=row.split_whitespace().map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
        assert_eq!(v.len(),54);
        let s=v.chunks_exact(3).map(|t|[t[0],t[1],t[2]]).collect::<Vec<_>>();
        run(&[p,q,p^q],&s,&mut stats,&mut all,&mut hist);
        if stats[0]%500==0{println!("progress {:?} distinct {}",stats,all.len())}
    }
    println!("totals {:?} distinct {} hist {:?}",stats,all.len(),hist);
    std::fs::write(&args[3],all.into_iter().flatten().collect::<Vec<_>>()).unwrap();
    assert_eq!(stats[4],0)
}
