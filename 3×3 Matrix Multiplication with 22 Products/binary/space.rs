//! Capacities for nonzero cosets modulo a given first-mode subspace.
//! Vectors in the three matrix modes are in trace order.
//! classes.tsv holds representatives by orthogonal complement.
#![allow(dead_code)]
use std::collections::{BTreeMap,HashMap};
pub fn tr(x:usize)->usize {(x&273)|((x&34)<<2)|((x&136)>>2)|((x&4)<<4)|((x&64)>>4)}
pub fn parity(a:usize)->bool {a.count_ones()&1!=0}
pub fn mul(mut x:usize,y:usize)->usize {
    let mut z=0;
    while x!=0 {let b=x.trailing_zeros() as usize;x&=x-1;z^=((y>>(3*(b%3)))&7)<<(3*(b/3));}
    z
}
pub fn rank(x:usize)->usize {let (a,b,c)=(x&7,(x>>3)&7,x>>6);let u=a|b|c;
    if u==0 {return 0}
    if [a,b,c].iter().all(|&v|v==0||v==u){return 1}
    2+(a!=0&&b!=0&&c!=0&&a!=b&&a!=c&&b!=c&&a^b^c!=0) as usize
}
pub fn gl()->Vec<usize>{(1..512).filter(|&x|rank(x)==3).collect()}
pub fn group()->Vec<[u16;512]> {
    let gl=gl();
    let mut g=Vec::with_capacity(56448);
    let rows=gl.iter().map(|&p|std::array::from_fn::<_,512,_>(|x|mul(p,x))).collect::<Vec<_>>();
    for &p in &gl {
        let mut l=[0;512];
        for (x,v) in l.iter_mut().enumerate(){*v=mul(x,p)}
        for r in &rows {
            let y=std::array::from_fn(|x|r[l[x]] as u16);
            g.push(y);
            g.push(y.map(|u|tr(u as usize) as u16));
        }
    }
    assert_eq!(g.len(),56448);g
}
pub fn span(b:&[usize])->Vec<usize>{
    let mut s=vec![0];
    for &x in b {for j in 0..s.len(){s.push(x^s[j])}}
    s.sort_unstable();s.dedup();s
}
pub fn reduce(xs:&[usize])->Vec<usize>{
    let mut r=[0;9];
    for &v in xs {
        let mut x=v;
        while x!=0 {
            let i=x.ilog2() as usize;
            if r[i]==0 {r[i]=x;break}
            x^=r[i];
        }
    }
    for i in 0..9 {for j in i+1..9 {if r[j]>>i&1!=0 {r[j]^=r[i]}}}
    r.into_iter().filter(|&v|v!=0).collect()
}
pub fn table()->Vec<(usize,usize,Vec<usize>)>{
    include_str!("classes.tsv").trim().trim_start_matches('\u{feff}').lines()
        .map(|s|{let v:Vec<usize>=s.split_whitespace().map(|v|v.parse().unwrap()).collect();
                  (v[0],v[1],v[2..].to_vec())}).collect()
}
pub fn dual_apply(g:&[u16;512],v:usize)->usize {
    let mut r=0;
    for i in 0..9{r|=(parity(v&g[1<<i] as usize) as usize)<<i}
    r
}
pub fn canonical_key(ys:&[usize])->u128 {
    let mut r=[0usize;9];
    for &v in ys {
        let mut x=v;
        while x!=0 {
            let i=x.ilog2() as usize;
            if r[i]==0{r[i]=x;break}
            x^=r[i];
        }
    }
    let mut z=0;
    for i in 0..9 {if r[i]!=0{z=(z<<9)|r[i] as u128;
        for j in i+1..9 {if r[j]>>i&1!=0 {r[j]^=r[i]}}
    }}
    z
}
pub fn from_key(mut x:u128)->Vec<usize>{
    let mut s=vec![];
    while x!=0{s.push((x&511) as usize);x>>=9}
    s
}
#[derive(Clone)]
pub struct Flat{pub id:usize, pub lb:usize, pub pts:Vec<usize>,pub dual:u128}
pub struct Quotient{
    pub base:Vec<usize>, pub points:Vec<usize>, pub index:[usize;512], pub stab:Vec<Vec<usize>>,
    pub flats:Vec<Flat>, pub lb:usize, pub id:usize, pub plb:Vec<usize>,pub pid:Vec<usize>,
}
pub fn quotient(base:&[usize])->Quotient{
    let s=span(base);
    assert_eq!(s.len(),1<<base.len());
    let mut points=vec![];
    let mut index=[usize::MAX;512];
    for x in 1..512{
        if s.contains(&x)||index[x]!=usize::MAX{continue}
        for y in &s{index[x^y]=points.len()}
        points.push(x)
    }
    let g=group();
    let stab:Vec<Vec<usize>>=g.iter().filter(|h|base.iter().all(|&v|s.contains(&(h[v] as usize))))
             .map(|h|points.iter().map(|&x|index[h[x] as usize]).collect()).collect();
    let mut keys=HashMap::new();
    let mut ab=vec![Vec::new();512];
    for (i,h) in g.iter().enumerate(){ab[dual_apply(h,base[0])].push(i)}
    for (id,lb,r) in table(){
        if r.len()>9-base.len(){continue}
        let root=canonical_key(&r);
        assert_eq!(r.len(),from_key(root).len());
        for a in 1..512{
            if ab[a].is_empty()||r.iter().any(|&x|parity(x&a)){continue}
            for &j in &ab[a] {
                let h=&g[j];
                let mut z=[0;9];
                for (i,&y) in r.iter().enumerate(){z[i]=h[y] as usize}
                if base[1..].iter().any(|&b|z[..r.len()].iter().any(|&x|parity(x&b))){continue}
                let key=canonical_key(&z[..r.len()]);
                if let Some(old)=keys.insert(key,(id,lb)){assert_eq!(old,(id,lb))}
            }
        }
    }
    // Sum over the Grassmannian of the quotient dimension.
    let n=9-base.len();
    let mut q=1;let mut total=q;
    for i in 1..=n {q=q*((1usize<<(n+1-i))-1)/((1usize<<i)-1);total+=q}
    assert_eq!(keys.len(),total);
    let mut flats=Vec::new();
    let mut plb=vec![0;points.len()];
    let mut pid=plb.clone();
    let (mut main,mut bound)=(0,0);
    for (dual,(id,lb)) in keys {
        let d=from_key(dual);
        let pts:Vec<_>=points.iter().enumerate().filter_map(|(i,&x)|
            d.iter().all(|&v|!parity(v&x)).then_some(i)).collect();
        if pts.is_empty(){main=id;bound=lb;}
        if pts.len()==1{plb[pts[0]]=lb;pid[pts[0]]=id;}
        flats.push(Flat{id,lb,pts,dual});
    }
    flats.sort_unstable_by_key(|f|f.dual);
    Quotient{base:base.to_vec(),points,index,stab,flats,lb:bound,id:main,plb,pid}
}
pub fn thin(q:&Quotient,cost:usize,low:usize)->Vec<(usize,Vec<usize>)>{
    let eligible=q.allowed(cost,low);
    let mut cf:HashMap<Vec<usize>,usize>=HashMap::new();
    for f in &q.flats{
        let cap=cost.checked_sub(f.lb).unwrap();
        let mut sel=vec![];let mut wt=0;
        for &x in &f.pts {if eligible[x]{sel.push(x);wt+=cost-q.plb[x]}}
        if wt>cap {let v=cf.entry(sel).or_insert(cost);*v=cap.min(*v)}
    }
    let mut cand:Vec<_>=cf.into_iter().map(|(s,cap)|(cap,s)).collect();
    cand.sort_unstable_by(|a,b|a.0.cmp(&b.0).then(b.1.len().cmp(&a.1.len())).then(a.1.cmp(&b.1)));
    let mut res=vec![];
    let mut inc=vec![vec![];q.points.len()];
    let mut masks:Vec<[u64;4]>=vec![];
    for (cap,s) in cand{
        let mut mask=[0u64;4];for &x in &s{mask[x/64]|=1<<(x%64)}
        let x=*s.iter().min_by_key(|&&z|inc[z].len()).unwrap();
        if inc[x].iter().any(|&i:&usize|mask.iter().zip(&masks[i]).all(|(&v,&w)|v&!w==0)){continue}
        for &y in &s{inc[y].push(res.len())}
        masks.push(mask);
        res.push((cap,s));
    }res
}
impl Quotient{
    pub fn low(&self)->Vec<usize>{
        let b=span(&self.base);
        self.points.iter().map(|&x|b.iter().map(|&y|rank(x^y)).min().unwrap()).collect()
    }
    pub fn allowed(&self,cost:usize,lim:usize)->Vec<bool>{
        self.low().into_iter().enumerate().map(|(i,r)|r<=lim&&self.plb[i]<cost).collect()
    }
}
fn main(){
    let args:Vec<usize>=std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    let start=std::time::Instant::now();
    let q=quotient(&args);
    println!("base {:?} class {} lb {} stab {} flats {} ({:?})",args,q.id,q.lb,q.stab.len(),q.flats.len(),start.elapsed());
    let low=q.low();
    let mut rows=BTreeMap::new();
    for (i,&k) in q.pid.iter().enumerate(){*rows.entry((k,low[i],q.lb-q.plb[i])).or_insert(0usize)+=1}
    println!("(class, min rank, capacity) => {:?}",rows);
    for lim in [1,3]{
        let c=thin(&q,q.lb,lim);
        let mut hist=BTreeMap::new();
        for (cap,s) in &c{
            let count=hist.entry(*cap).or_insert((0,0));count.0+=1;count.1+=s.len()
        }
        println!("lim {} inequalities {} counts,incidences {:?} {:?}",lim,c.len(),hist,start.elapsed());
    }
}

