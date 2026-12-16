// Simple points and connected components in the two rank-17 quotients.
use std::collections::BTreeMap;
type Full=[Term;17];
fn row(r:&[u8])->(usize,Full){
    assert_eq!(r.len(),104);
    let at=|k:usize|u16::from_le_bytes([r[2*k],r[2*k+1]])as usize;
    (at(0),std::array::from_fn(|i|std::array::from_fn(|j|at(1+3*i+j))))
}
fn av(a:usize,b:usize)->u64{
    let mut x=a;let mut z=0;
    while x!=0{z|=(b as u64)<<(9*x.trailing_zeros());x&=x-1}z
}
#[derive(Clone,Debug)]
struct Cell{
    a:usize, m:Vec<usize>, b:Vec<usize>,index:usize,
}
impl Cell{
    fn dim(&self)->usize{self.m.len()}
}
struct Component{mask:usize,all:Vec<Cell>}
fn decompose(f:&Full)->Vec<Component>{
    let mut sets:Vec<usize>=(0..17).map(|i|1<<i).collect();
    let mut cells=vec![];
    for a in 1..64usize{
        let pivot=a.trailing_zeros()as usize;
        let mut e=[0u64;54];
        let mut k=Cell{a,m:vec![],b:vec![],index:0};
        for (j,&[x,b,_])in f.iter().enumerate(){
            // Drop the pivot coordinate before storing witnesses.
            let y=x^((x>>pivot&1)*a);
            let low=(1<<pivot)-1;
            let mut z=av(y&low|(y>>1)&!low,b)|(1u64<<(45+j));
            loop{
                let i=z.trailing_zeros()as usize;
                if i>=45{
                    let m=(z>>45)as usize;let mut h=m;let mut v=0;let mut mk=0;
                    while h!=0{
                        let i=h.trailing_zeros()as usize;h&=h-1;
                        v^=((f[i][0]>>pivot)&1)*f[i][1];mk|=sets[i]
                    }
                    assert_ne!(v,0);k.m.push(m);k.b.push(v);
                    // The span at this a consists entirely of simple pairs.
                    // All positions used by the current cell are connected.
                    if k.m.len()>1{mk|=sets[k.m[0].trailing_zeros()as usize]}
                    let mut g=mk;while g!=0{sets[g.trailing_zeros()as usize]=mk;g&=g-1}
                    break
                }
                if e[i]==0{e[i]=z;break}
                z^=e[i]
            }
        }
        if k.dim()>0{assert!(k.dim()<=3);cells.push(k)}
    }
    let mut groups=BTreeMap::new();
    for c in cells{
        let m=sets[c.m[0].trailing_zeros()as usize];
        let g=groups.entry(m).or_insert_with(||Component{mask:m,all:vec![]});
        assert!(c.m.iter().all(|&x|x&!m==0));g.all.push(c)
    }
    assert_eq!(groups.keys().fold(0,|x,&y|x|y),131071);
    groups.into_values().collect()
}
fn r9(mut v:usize,e:&mut[usize;9])->usize{
    while v!=0{
        let i=v.trailing_zeros()as usize;
        if e[i]==0{e[i]=v;return 1}
        v^=e[i]
    }0
}
fn cross(f:&Full,s:usize)->(usize,usize){
    let mut l=[0;9];let mut r=[0;9];let (mut x,mut y)=(0,0);
    let mut m=s;
    while m!=0{
        let i=m.trailing_zeros()as usize;m&=m-1;
        x+=r9(f[i][1],&mut l);y+=r9(f[i][2],&mut r)
    }
    (x,y)
}
fn relations(all:&[Cell])->(usize,Vec<[usize;3]>){
    let mut p=[(0usize,0usize);17];let mut k=vec![];
    let mut vars=0;
    for c in all{for &y in &c.m{
        let mut v=y;let mut z=1<<vars;vars+=1;
        while v!=0{
            let i=v.trailing_zeros()as usize;
            if p[i].0==0{p[i]=(v,z);break}
            v^=p[i].0;z^=p[i].1
        }
        if v==0{k.push(z)}
    }}
    assert!(vars<64);
    let mut j=0;
    let tags=all.iter().map(|c|{
        let mut t=[0;3];
        for i in 0..c.dim(){for (r,&v)in k.iter().enumerate(){t[i]|=((v>>j)&1)<<r}j+=1}t
    }).collect();
    (k.len(),tags)
}
fn subs(n:usize)->Vec<(Vec<usize>,Vec<usize>)>{
    let mut out=vec![(vec![],(0..n).map(|j|1<<j).collect())];
    if n==0{return out}
    for i in 1usize..1<<n{
        let h=i.trailing_zeros();
        let b=(0..n).filter(|&j|j!=h as usize).map(|j|(1<<j)^((i>>j&1)<<h)).collect::<Vec<usize>>();
        out.push((vec![i],b))
    }
    if n==3{
        let z=out[1..].iter().map(|(a,b)|(b.clone(),a.clone())).collect::<Vec<_>>();
        out.extend(z)
    }
    if n>=2{out.push(((0..n).map(|j|1<<j).collect(),vec![]))}
    assert_eq!(out.len(),[1,2,5,16][n]);out
}
fn push(e:&mut [usize;18],mut p:usize)->bool{
    while p!=0{
        let k=p.trailing_zeros()as usize;
        if e[k]==0{e[k]=p;return true}
        p^=e[k]
    }
    false
}
struct OptionSub{eq:Vec<usize>,basis:Vec<usize>}
fn choices(g:&Component)->(usize,Vec<Vec<OptionSub>>){
    let (d,tags)=relations(&g.all);
    let mut v=vec![];
    for (c,h)in g.all.iter().zip(tags){
        let mut w=vec![];
        for (eq,basis)in subs(c.dim()){
            let norm=eq.iter().map(|&x|(0..3).fold(0,|z,j|z^(((x>>j)&1)*h[j]))).collect::<Vec<_>>();
            let mut e=[0;18];
            if norm.iter().all(|&x|push(&mut e,x)){w.push(OptionSub{eq:norm,basis})}
        }
        v.push(w)
    }
    (d,v)
}
fn counts(v:&[Vec<OptionSub>],e:[usize;18],d:usize)->(u64,u64){
    if v.is_empty(){return if d==0{(1,1)}else{(0,0)}}
    let mut a=0;let mut b=0;
    for sub in &v[0]{
        let mut t=e;
        if sub.eq.iter().all(|&x|push(&mut t,x)){
            let (l,r)=counts(&v[1..],t,d-sub.eq.len());
            a+=l;b+=r*[1,1,3,28][sub.basis.len()]
        }
    }
    (a,b)
}

