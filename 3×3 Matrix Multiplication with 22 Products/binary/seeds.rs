//! Analyze projected first-factor profiles by separating repetitions and points
//! of higher minimum matrix rank.
mod space;
use space::*;
use std::collections::BTreeMap;
pub fn bits(x:u64)->impl Iterator<Item=usize>{
    let mut y=x;std::iter::from_fn(move||{if y==0{return None}let j=y.trailing_zeros()as usize;y&=y-1;Some(j)})
}
#[derive(Default)]
pub struct Stats{pub visited:u64,pub ok:u64,pub raw:f64,pub cut:u64,pub samples:u64}
fn choose(n:usize,t:usize)->f64{
    if t>n{return 0.0}
    (1..=t).fold(1.,|s,j|s*(n+1-j) as f64/j as f64)
}
pub fn prepare(b:&[usize]){
    let mut q=quotient(b);let r=q.lb;let min=q.low();
    let mut lift=0;
    for f in &mut q.flats{
        if [375,399,403,405,409,452].contains(&f.id){f.lb+=1;lift+=1}
        if f.pts.len()==1{q.plb[f.pts[0]]=f.lb}
    }
    let low:Vec<usize>=(0..min.len()).filter(|&i|min[i]==1&&q.plb[i]<r).collect();
    let mut high:Vec<_>=(0..min.len()).filter(|&i|min[i]>1&&q.plb[i]<r).collect();
    let h=high.len();
    high.extend(low.iter().copied().filter(|&i|q.plb[i]+1<r));
    let n=high.len();
    let cost:Vec<_>=high.iter().map(|&i|r-q.plb[i]).collect();
    let mut ct=BTreeMap::new();for &i in &high{*ct.entry((q.pid[i],min[i],r-q.plb[i])).or_insert(0)+=1}
    println!("class {} low {} high {} dup {} lifts {} {:?}",q.id,low.len(),h,n-h,lift,ct);
    if n>63||low.len()>63{return}
    if (0..n).any(|j|cost[j]!=(if j<h{1}else{2})){return}
    let fs=thin(&q,r,3);
    let hh=(1u64<<h)-1;
    let all=(1u64<<n)-1;
    let mut hard=vec![];
    let mut near=vec![];
    let mut masks=vec![];
    let mut conflict=vec![0u64;n];
    for (c,p) in fs{
        let m=high.iter().enumerate().fold(0u64,|x,(j,&v)|x|((p.contains(&v) as u64)<<j));
        let l=low.iter().enumerate().fold(0u64,|x,(j,&v)|x|((p.contains(&v) as u64)<<j));
        let sum=(m.count_ones()+(m&!hh).count_ones()) as usize;
        if sum>c {hard.push((m,l,c))}
        if sum>=c{near.push((m,l,c))}
        masks.push((m,l,c));
        if c<4{
            for i in bits(m){for j in bits(m){if i!=j&&cost[i]+cost[j]>c{conflict[i]|=1<<j}}}
        }
    }
    println!("near {} hard {} all {} conflict {:?}",near.len(),hard.len(),masks.len(),conflict.iter().map(|c|c.count_ones()).collect::<Vec<_>>());
    let group:Vec<Vec<u64>>=q.stab.iter().map(|p|high.iter().map(|&v|1u64<<high.iter().position(|&x|x==p[v]).unwrap()).collect()).collect();
    let mut stack=vec![(0u64,all)];let mut stats:BTreeMap<(u32,u32),Stats>=BTreeMap::new();
    let mut visited=0;
    let start=std::time::Instant::now();
    'st:while let Some((m,mut avail))=stack.pop(){
        visited+=1;
        if visited>20_000_000{println!("sample only");break}
        let a=(m&hh).count_ones();let v=(m&!hh).count_ones();
        let entry=stats.entry((a,v)).or_default();entry.visited+=1;
        let wt=(a+2*v)as usize;if wt>r{continue}
        // Always extend every independent seed, independently of canonicality.
        let mut pleft=avail;
        while pleft!=0{
            let i=pleft.trailing_zeros()as usize;pleft&=pleft-1;
            stack.push((m|1<<i,pleft&!conflict[i]))
        }
        let mut stab=0;
        for g in &group{
            let y=bits(m).fold(0,|x,i|x|g[i]);
            if y<m{continue 'st}
            if y==m{stab+=1}
        }
        let mut allowed=(1u64<<low.len())-1;
        for i in bits(m&!hh){allowed&=!(1<<low.iter().position(|&x|x==high[i]).unwrap())}
        for &(flag,k,c) in &near{
            if c>wt{continue}
            let t=flag&m;let z=(t.count_ones()+(t&!hh).count_ones()) as usize;
            if z>c{continue 'st}
            if z==c{allowed&=!k}
        }
        let left=r-wt;let remaining=allowed.count_ones() as usize;
        for &(flag,k,c) in &masks{
            let t=flag&m;let z=(t.count_ones()+(t&!hh).count_ones()) as usize;
            if left+z>(allowed&!k).count_ones()as usize+c{entry.cut+=1;continue 'st}
        }
        entry.ok+=1;
        let mult=choose(remaining,left)/stab as f64;
        entry.raw+=mult;
        if mult>=1.0e7{entry.samples+=1}
        if mult>1e8 {
            let mut gs=vec![];
            for &(flag,l,c)in &masks{
                let t=flag&m;let z=(t.count_ones()+(t&!hh).count_ones())as usize;
                let l=l&allowed;
                if l.count_ones()as usize>c-z{gs.push((l,(c-z)as u32))}
            }
            gs.sort_unstable_by_key(|&(l,c)|10000*c/l.count_ones());
            let ch:Vec<usize>=bits(allowed).collect();
            let mut hits=0;let mut rng=m+19729374323u64;
            let trials=200000;
            for _ in 0..trials {
                let mut s=0u64;
                while s.count_ones() < left as u32{
                    rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;
                    s|=1<<ch[((rng as u128*remaining as u128)>>64)as usize]
                }
                if !gs.iter().any(|&(l,c)|(l&s).count_ones()>c){hits+=1}
            }
            println!("{} {} {:09x} left {} of {} stab {} pairs {} hits {} est {:.2e} raw {:.2e}",a,v,m,left,remaining,stab,gs.iter().filter(|g|g.1==1).count(),hits,mult*hits as f64/trials as f64,mult);
        }
    }
    for (k,s) in stats{println!("{:?} visited {} ok {} cut {} >1e7 {} raw/stab {:.3e}",k,s.visited,s.ok,s.cut,s.samples,s.raw)}
    println!("total visited {} {:?}",visited,start.elapsed());
}
fn main(){
    let a:Vec<_>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();prepare(&a)
}
