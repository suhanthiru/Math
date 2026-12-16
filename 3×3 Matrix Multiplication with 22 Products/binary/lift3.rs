//! Full length-23 lifts of a 20-term quotient by a two-space.
//! The affine rank-one and rank-two searches use a Gray walk. The shared
//! summand case tries all six possible peelings of a single rank-two slice.
mod space;
include!("fiber_core.rs");
use std::collections::{BTreeMap,BTreeSet};
fn rankone(m:M)->Option<Pair>{
    assert!(m!=0);
    let mut v=m;let mut p=0;let mut q=0;
    for i in 0..9{
        let y=(v&511)as usize;v>>=9;
        if y==0{continue}
        if p==0{p=y}else if y!=p{return None}
        q|=1<<i;
    }
    assert_eq!(m,atom(p,q));Some((p,q))
}
type Entry=(usize,M);
fn fiber(s:&[Term],f:usize)->(Vec<Entry>,Vec<Entry>){
    let mut m=residual(s,f);let ps=s.iter().map(|&[_,b,c]|atom(b,c)).collect::<Vec<_>>();
    let mut r1=vec![];let mut r2=vec![];
    for n in 0..1usize<<s.len(){
        if n>0{m^=ps[n.trailing_zeros()as usize]}
        let key=n^(n>>1);
        if ranktwo(m){r2.push((key,m))}
        else if rankone(m).is_some(){r1.push((key,m))}
    }
    (r1,r2)
}
fn record(s:&[Term],k:usize,a:usize,l:usize,b:usize,last:[Term;3],out:&mut BTreeSet<Vec<u8>>){
    let mut u=s.to_vec();
    for (j,t)in u.iter_mut().enumerate(){t[0]^=a*(k>>j&1)^b*(l>>j&1)}
    u.extend(last);
    validate(&u);
    if has_w(&u){panic!("W found in {:?}",u)}
    u.sort_unstable();
    let mut bytes=vec![];
    for t in u{for x in t{bytes.extend_from_slice(&(x as u16).to_le_bytes())}}
    out.insert(bytes);
}
fn main(){
    let a:Vec<_>=std::env::args().skip(1).collect();
    let p:usize=a[0].parse().unwrap();let q:usize=a[1].parse().unwrap();
    assert!(p!=q&&p>0&&q>0&&p<512&&q<512);
    let line=[p,q,p^q];
    let mut sol=BTreeSet::new();let mut count=[0usize;5];
    let mut hist=BTreeMap::new();
    for row in std::fs::read_to_string(&a[2]).unwrap().lines(){
        let v=row.split_whitespace().map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
        assert_eq!(v.len(),60);
        let s=v.chunks_exact(3).map(|t|[t[0],t[1],t[2]]).collect::<Vec<_>>();
        assert!(s.iter().all(|t|!line.contains(&t[0])&&t[0]>0));
        for f in 1..512{if !parity(p&f)&&!parity(q&f){assert_eq!(residual(&s,f),0)}}
        let low=s.iter().filter(|t|rank(t[0])==1||line.iter().any(|&a|rank(t[0]^a)==1)).count();
        let r:Vec<_>=(0..3).map(|i|fiber(&s,bitdual(line[(i+1)%3],line[i]))).collect();
        assert!(r.iter().filter(|(one,_)|!one.is_empty()).count()<=1);
        count[0]+=1;
        for i in 0..3{
            let a=line[i];count[1]+=r[i].0.len();count[2]+=r[i].1.len();
            for j in 0..3{
                if i==j{continue}
                let b=line[j];
                for &(l,y)in &r[i].0{
                    let (z,w)=rankone(y).unwrap();
                    for &(k,x)in &r[j].1{
                        for ((u,v),(d,e))in splits(x){
                            count[3]+=1;*hist.entry((low,a,b)).or_insert(0usize)+=1;
                            record(&s,k,a,l,b,[[a,u,v],[a,d,e],[b,z,w]],&mut sol);
                        }
                    }
                }
                if j<i{continue}
                // Distinct factors. Peel the shared term from both slices.
                for &(k,x)in &r[j].1{
                    for &(l,y)in &r[i].1{
                        for (c,d)in splits(x){
                            for ((u,v),(z,w))in [(c,d),(d,c)]{
                                let m=y^atom(u,v);
                                if m==0{continue}
                                if let Some((b1,c1))=rankone(m){
                                    count[4]+=1;
                                    record(&s,k,a,l,b,[[a^b,u,v],[a,z,w],[b,b1,c1]],&mut sol)
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("totals {:?} distinct {} hist {:?}",count,sol.len(),hist);
    std::fs::write(&a[3],sol.into_iter().flatten().collect::<Vec<_>>()).unwrap()
}
