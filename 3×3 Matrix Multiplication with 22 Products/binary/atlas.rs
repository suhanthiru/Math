//! Quotient lattice in coordinates chi_0,...,chi_{k-1}.
//! The class data are external lower bounds. Every inclusion and map is
//! recovered here by applying genuine left/right/transpose symmetries.
#![allow(dead_code)]
use crate::space::*;
use std::collections::HashMap;
#[derive(Debug,Clone)]
pub struct Edge{
    pub id:usize, // smaller quotient class
    pub to:Vec<usize>, // full map on vectors; kernel {0,p}
}
#[derive(Debug,Clone)]
pub struct Model{
    pub id:usize,
    pub rank:usize,
    pub dim:usize,
    pub forms:Vec<usize>,
    pub proj:Vec<usize>,
    pub edges:Vec<Edge>,
}
pub fn lin(b:&[usize],mut x:usize)->usize {
    let mut y=0;
    while x!=0 {let i=x.trailing_zeros() as usize;y^=b[i];x&=x-1;}
    y
}
pub fn pr(b:&[usize],x:usize)->usize{
    b.iter().enumerate().fold(0,|v,(i,&y)|v|((parity(x&y) as usize)<<i))
}
pub fn dual_hyper(d:&[usize],x:usize)->Vec<usize>{
    let i=x.trailing_zeros() as usize;
    (0..d.len()).filter(|&j|j!=i).map(|j|d[j]^(d[i]*(x>>j&1))).collect()
}
pub fn atlas()->Vec<Model>{
    if let Ok(bytes)=std::fs::read("local_atlas.cache"){
        if let Some(r)=unpack(&bytes){return r}
    }
    let ms=fresh();
    let _=std::fs::write("local_atlas.cache",pack(&ms));
    ms
}
fn pack(ms:&[Model])->Vec<u8>{
    let mut z=vec![];
    for m in ms{
        for e in &m.edges {
            z.extend_from_slice(&(e.id as u16).to_le_bytes());
            for j in 0..m.dim{z.extend_from_slice(&(e.to[1<<j] as u16).to_le_bytes());}
        }
    }
    z
}
fn unpack(b:&[u8])->Option<Vec<Model>>{
    let mut z=b.chunks_exact(2).map(|v|u16::from_le_bytes([v[0],v[1]]) as usize);
    let mut ms=vec![];
    for (id,r,d) in table(){
        let forms:Vec<usize>=(0..1<<d.len()).map(|x|lin(&d,x)).collect();
        let proj:Vec<usize>=(0..512).map(|x|pr(&d,x)).collect();
        let mut edges=vec![];
        for _ in 0..forms.len(){
            let h=z.next()?;
            let mut s=vec![];for _ in 0..d.len(){s.push(z.next()?)}
            let to=(0..forms.len()).map(|x|lin(&s,x)).collect();
            edges.push(Edge{id:h,to});
        }
        ms.push(Model{id,rank:if id==495{23}else{r},dim:d.len(),forms,proj,edges});
    }
    if z.next().is_some(){None}else{Some(ms)}
}
pub fn fresh()->Vec<Model>{
    let mut models:Vec<Model>=vec![];
    let mut needed=HashMap::new();
    for (id,r,d) in table(){
        assert_eq!(id,models.len());
        let forms:Vec<usize>=(0..1<<d.len()).map(|x|lin(&d,x)).collect();
        let proj:Vec<usize>=(0..512).map(|x|pr(&d,x)).collect();
        assert_eq!(reduce(&d).len(),d.len());
        for p in 1..forms.len(){
            needed.insert(canonical_key(&dual_hyper(&d,p)),(usize::MAX,vec![]));
        }
        models.push(Model{id,rank:if id==495{23}else{r},dim:d.len(),forms,proj,edges:vec![]});
    }
    let g=group();
    let mut found=0;
    for (id,_,d) in table(){
        if d.len()==9 {continue}
        let mut img=[0;9];
        for h in &g {
            for (j,&x) in d.iter().enumerate(){img[j]=h[x] as usize}
            let k=canonical_key(&img[..d.len()]);
            if let Some(old)=needed.get_mut(&k){
                if old.0==usize::MAX{
                    *old=(id,img[..d.len()].to_vec());
                    found+=1
                }else{assert_eq!(old.0,id)}
            }
        }
    }
    assert_eq!(found,needed.len());

    for (id,_,d) in table(){
        let m=&mut models[id];
        let lookup:HashMap<usize,usize>=m.forms.iter().enumerate().map(|(i,&x)|(x,i)).collect();
        for p in 0..m.forms.len(){
            if p==0 {m.edges.push(Edge{id,to:(0..m.forms.len()).collect()});continue}
            let key=canonical_key(&dual_hyper(&d,p));
            let (next,im)=&needed[&key];
            let b:Vec<usize>=im.iter().map(|x|lookup[x]).collect();
            let to:Vec<usize>=(0..m.forms.len()).map(|v|pr(&b,v)).collect();
            for v in 0..to.len(){assert_eq!(to[v]==0,v==0||v==p)}
            m.edges.push(Edge{id:*next,to});
        }
    }
    for m in &models{
        for (p,e) in m.edges.iter().enumerate().skip(1){
            let n=&models[e.id];
            assert_eq!(n.dim+1,m.dim);
            // One hyperplane at a time, verify the pullback has the right rank
            // and is the entire annihilator of p.
            for z in 0..n.forms.len(){
                let y=(0..m.dim).fold(0,|s,i|s|((parity(e.to[1<<i]&z) as usize)<<i));
                assert!(!parity(p&y));
                assert_eq!(rank(m.forms[y]),rank(n.forms[z]));
            }
        }
    }
    models
}
pub fn report(){
    let time=std::time::Instant::now();let ms=atlas();
    let mut ct=[0;10];let mut dir=[0;10];let mut pos=[0;10];let mut rep=[0;10];
    for m in &ms{
        ct[m.dim]+=1;
        if m.dim<2{continue}
        let mut counts=[0;20];
        for a in 1..m.forms.len(){
            let q=&m.edges[a];let s=&ms[q.id];
            rep[m.dim]+=(s.rank+2<=m.rank) as usize;
            for x in 1..m.forms.len(){if x>=x^a{continue}
                let u=&ms[s.edges[q.to[x]].id];
                let cost=(u.rank+3).max(s.rank+2).max(ms[m.edges[x].id].rank+1).max(ms[m.edges[x^a].id].rank+1);
                dir[m.dim]+=1;pos[m.dim]+=(cost<=m.rank) as usize;
                counts[cost.saturating_sub(m.rank)]+=1
            }
        }
        if m.dim>=8{println!("{} k{} rank {} costs {:?}",m.id,m.dim,m.rank,&counts[..6]);}
    }
    println!("counts {:?}\nmarked {:?}\nrepeats {:?}\npossible {:?}\n{:?}",ct,dir,rep,pos,time.elapsed());
}
