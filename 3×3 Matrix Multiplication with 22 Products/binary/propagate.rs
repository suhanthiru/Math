//! Marked quotients. Mark (a,x) up to x -> x+a.
//! The special contribution costs 0,1,2 or 3 in ordinary products.
//! After eliminating u, a and x are mapped by the same linear map.
#![allow(dead_code)]
use crate::atlas::*;
use crate::space::*;
pub fn tidy(a:usize,x:usize)->usize{x.min(a^x)}
pub fn cost(a:usize,x:usize)->usize{2*(a!=0) as usize+(x!=0) as usize}
pub fn val(a:usize,x:usize,c:usize)->usize{if parity(a&c){2}else{parity(x&c) as usize}}
pub fn mark(m:&Model,a:usize,x:usize)->usize{(a<<m.dim)+tidy(a,x)}
#[derive(Clone)]
pub struct Bounds {pub mu:Vec<u8>,pub direct:Vec<u8>,pub init:Vec<u8>,pub reason:Vec<u8>}
pub fn at(ms:&[Model],bs:&[Bounds],e:&Edge,a:usize,x:usize)->usize{
    bs[e.id].mu[mark(&ms[e.id],e.to[a],e.to[x])] as usize
}
pub fn direct(ms:&[Model],m:&Model,a:usize,x:usize)->usize{
    let mut r=m.rank.saturating_sub(cost(a,x));
    let qa=&m.edges[a];let t=&ms[qa.id];
    r=r.max(t.rank.saturating_sub((x!=0) as usize));
    for y in [x,x^a]{r=r.max(ms[m.edges[y].id].rank.saturating_sub(if a==0{0}else if x==0{2}else{2}))}
    r=r.max(ms[t.edges[qa.to[x]].id].rank);
    r
}
pub fn mode_flat(m:&Model)->usize{
    [false,true].into_iter().map(|t|{
        let mut rows=vec![];
        for h in 0..m.dim{
            let y=m.forms[1<<h];
            let x=if t{tr(y)}else{y};
            rows.extend([x&7,x>>3&7,x>>6])
        }
        3*reduce(&rows).len()
    }).max().unwrap()
}
pub fn first_check(m:&Model,a:usize,x:usize,r:usize,lower:&[usize],flat:usize)->u8{
    let sp=cost(a,x);
    if r<m.dim||r+sp.min(2)<flat{return 2}
    // At least one ordinary contribution on every nonzero slice.
    let mut cap=0;let mut supp=vec![];
    for (u,&b) in lower.iter().enumerate().skip(1){
        if b<r{cap+=r-b;supp.push(u)}
    }
    if cap<r||reduce(&supp).len()<m.dim{return 3}
    if m.dim>=7&&supp.len()>65{return 0}
    for c in 1..m.forms.len(){
        let need=3*rank(m.forms[c])-val(a,x,c);
        let mut got=0;
        for &p in &supp{
            if parity(c&p){got+=r-lower[p];if got>=need{break}}
        }
        if got<need{return 4}
    }
    0
}
pub fn basic(ms:&[Model],capdim:usize)->Vec<Bounds>{
    let mut bs=vec![];
    for m in ms{
        let n=m.forms.len();
        let mut tab=Bounds{mu:vec![255;n*n],direct:vec![255;n*n],init:vec![255;n*n],reason:vec![0;n*n]};
        let flat=mode_flat(m);
        let mut lb=vec![0;n];
        for a in 0..n{
            for x in 0..n{
                if x>tidy(a,x){continue}
                let i=mark(m,a,x);
                let mut r=direct(ms,m,a,x);
                tab.direct[i]=r as u8;
                for (p,e) in m.edges.iter().enumerate().skip(1){
                    lb[p]=at(ms,&bs,e,a,x);
                    r=r.max(lb[p])
                }
                if r>tab.direct[i] as usize{tab.reason[i]=1}
                while m.dim<=capdim{
                    let reason=first_check(m,a,x,r,&lb,flat);
                    if reason==0{break}
                    r+=1;tab.reason[i]=reason;
                }
                tab.init[i]=r as u8;
                tab.mu[i]=r as u8;
            }
        }
        bs.push(tab);
    }
    bs
}
pub fn report(ms:&[Model],bs:&[Bounds]){
    for k in 1..=9{
        let mut ct=[[0usize;7];4];let mut reasons=[0;12];
        for m in ms.iter().filter(|m|m.dim==k){
            let b=&bs[m.id];
            for a in 0..m.forms.len(){for x in 0..m.forms.len(){
                if x>tidy(a,x){continue}
                let i=mark(m,a,x);
                let f=cost(a,x);
                let q=&mut ct[f];
                q[0]+=1;
                q[1]+=(b.direct[i] as usize+f<=m.rank) as usize;
                q[2]+=(b.init[i] as usize+f<=m.rank) as usize;
                q[3]+=(b.mu[i] as usize+f<=m.rank) as usize;
                q[4]+=(b.mu[i]>b.direct[i]) as usize;
                q[5]+=(b.mu[i] as usize+f<=m.rank+1) as usize;
                q[6]+=b.mu[i] as usize;
                if f==3{reasons[b.reason[i] as usize]+=1}
            }}
        }
        println!("k{} ordinary {:?}, single {:?}, double {:?}, W {:?}, reason {:?}",k,ct[0],ct[1],ct[2],ct[3],reasons)
    }
}

