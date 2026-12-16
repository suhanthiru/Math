//! A profile generator for the class-484 line {10,19,25}.
//! Every nonzero coset of positive capacity has a rank-one representative.
//! The 16+24+3 types here are intrinsic to the line and are preserved
//! by its 576 stabilizers. Bits 40-45 are three unary counters of size 2.
#![allow(dead_code)]
use crate::space::*;
use std::collections::BTreeMap;
pub const LINE:[usize;2]=[10,19];
pub const R:usize=20;
pub fn order()->Vec<usize>{
    let s=span(&LINE);
    let mut a=vec![];
    for x in 1..512{
        if rank(x)!=1 || s.iter().any(|&y|rank(x^y)==1&&(x^y)<x){continue}
        a.push(x);
    }
    let key=|x:usize|if x&256!=0{0}else if x&484!=0{1}else{2};
    a.sort_by_key(|&x|key(x));
    // The complement of the upper-left 2 by 2 block is 0b111100100.
    assert_eq!((0..3).map(|i|a.iter().filter(|&&x|key(x)==i).count()).collect::<Vec<_>>(),[16,24,3]);
    let t=a.split_off(40);
    for x in t{a.extend([x,x])}
    a
}
pub fn forms()->Vec<usize>{
    let v=reduce(&(1..512).filter(|&x|LINE.iter().all(|&y|!parity(x&y))).collect::<Vec<_>>());
    assert_eq!(v.len(),7);
    (0..128).map(|x|v.iter().enumerate().filter(|&(i,_)|x>>i&1!=0).fold(0,|x,(_,y)|x^y)).collect()
}
pub fn act(mut x:u64,p:&[u64])->u64{
    let mut t=0;
    while x!=0{let i=x.trailing_zeros() as usize;x&=x-1;t|=p[i]}
    t
}
#[derive(Clone)]
struct Perm{
    d:[u64;16],
    e:[u64;24],
    h:[u64;6],
}
#[derive(Clone)]
pub struct Tile{pub d:u64,stab:Vec<usize>}
pub struct Problem{
    pub order:Vec<usize>,pub tiles:Vec<Tile>,group:Vec<Perm>,pub guards:Vec<(u64,u32)>,
    shifts:[Vec<(u64,[i8;3])>;6], pub cost:Box<[[i8;128];2]>, pub tab:Vec<[i8;128]>,
}
pub fn masks(order:&[usize])->Vec<(u64,u32)>{
    forms().iter().map(|&x|(
        order.iter().enumerate().map(|(j,&p)|(parity(x&p) as u64)<<j).sum(),
        (rank(x)*3) as u32
    )).collect()
}
fn weight(mask:u64,ms:&[(u64,u32)])->[i8;128]{
    std::array::from_fn(|j|(mask&ms[j].0).count_ones() as i8)
}
fn group_kernel(q:&Quotient)->usize{
    q.stab.iter().filter(|s|s.iter().enumerate().all(|(i,&x)|q.plb[i]==R||x==i)).count()
}
pub fn prepare()->Problem{
    let q=quotient(&LINE);
    assert_eq!((q.id,q.lb,q.stab.len()),(484,R,576));
    let order=order();
    let pts:Vec<usize>=order.iter().map(|&x|q.index[x]).collect();
    for i in 0..q.points.len(){assert_eq!(pts.iter().filter(|&&p|p==i).count(),R-q.plb[i])}
    assert!(q.flats.iter().any(|f|f.lb>=15&&pts[40..].iter().all(|i|f.pts.contains(i))));
    assert_eq!(group_kernel(&q),1);
    let masks=masks(&order);
    let mut group=vec![];
    for p in &q.stab{
        let f=|i:usize|pts.iter().position(|&j|j==p[pts[i]]).unwrap();
        let d:[u64;16]=std::array::from_fn(|i|1<<f(i));
        let e=std::array::from_fn(|i|1<<(f(i+16)-16));
        let h=std::array::from_fn(|i|1<<(f(40+(i&!1))-40+i%2));
        for s in [&d[..],&e[..],&h[..]]{assert_eq!(s.iter().fold(0,|x,&y|x|y),(1u64<<s.len())-1)}
        group.push(Perm{d,e,h})
    }
    let mut tiles=vec![];
    for d in 0u64..65536{
        if d.count_ones()<3{continue}
        let mut st=vec![];
        for (i,p) in group.iter().enumerate(){
            let z=act(d,&p.d);
            if z<d {st.clear();break}
            if z==d{st.push(i)}
        }
        if !st.is_empty(){tiles.push(Tile{d,stab:st})}
    }
    assert_eq!(tiles.iter().map(|t|576/t.stab.len()).sum::<usize>(),65536-1-16-120);
    let mut guards=vec![];
    for (cap,set) in thin(&q,R,3){
        let msk=pts.iter().enumerate().fold(0,|v,(i,k)|v|((set.contains(k) as u64)<<i));
        // Dimension-6 hyperplanes are tested explicitly below.
        if masks.iter().any(|&(a,b)|a^msk==(1<<46)-1 && R==cap+b as usize){continue}
        guards.push((msk,cap as u32))
    }
    guards.sort_by_key(|&(s,c)|(1000*c/s.count_ones(),c,s));
    let mut hm=[0u64;3];
    for i in 0..3{hm[i]=3<<(40+i*2)}
    let mut shifts:[Vec<(u64,[i8;3])>;6]=Default::default();
    for a in 0..3{for b in 0..3{for c in 0..3{
        if a+b+c<=5{
            let u=(1<<a)-1|(((1<<b)-1)<<2)|(((1<<c)-1)<<4);
            shifts[a+b+c].push((u,[(b+c) as i8,(a+c) as i8,(a+b) as i8]));
        }
    }}}
    let mut v=vec![];
    for i in 0..4{
        for &(a,b) in &masks{
            let h=a>>40;
            if (i==0 && h==0) || (i>0 && h==(63^(3<<(2*(i-1))))) {v.push((a,b))}
        }
        assert_eq!(v.len(),(i+1)*32)
    }
    let cost=Box::new([std::array::from_fn(|i|v[i].1 as i8),[0i8;128]]);
    let mut tab=vec![];
    for j in 0..2{
        for i in 0..4096{tab.push(weight((i as u64)<<(16+12*j),&v))}
    }
    // D vectors in the same order as the B,C lookup tables.
    for t in &tiles{tab.push(weight(t.d,&v))}
    Problem{order,tiles,group,guards,shifts,cost,tab}
}
#[inline(always)]
fn deficits(z:&[i8;128],t:&[i8;128])->[i8;4]{
    std::array::from_fn(|j|{
        let mut best=0i8;
        for k in 0..32{
            let i=j*32+k;
            best=best.max(z[i]-t[i]);
        }
        best
    })
}
#[derive(Clone,Default,Debug)]
pub struct Counts{
    pub outer:u64,pub weights:u64,pub valid:u64,pub orbit:u64,pub digest:u64,
}
impl Problem{
    pub fn generate<F:FnMut(u64)->bool>(&self,idx:usize,mut emit:F)->Counts{
        let mut n=Counts::default();
        let t=&self.tiles[idx];let d=t.d;
        let need=(R as u32).saturating_sub(d.count_ones());
        let mut wlists=vec![Vec::new();13];
        for b in 0..4096u32{wlists[b.count_ones() as usize].push(b as usize)}
        let v:[i8;128]=std::array::from_fn(|i|self.cost[0][i]-self.tab[8192+idx][i]);
        let mut skip=vec![];
        for &j in &t.stab{
            let g=&self.group[j];
            if g.e.iter().enumerate().any(|(i,&a)|a!=1<<i)||g.h.iter().enumerate().any(|(i,&a)|a!=1<<i){skip.push(j)}
        }
        let mut equal=Vec::with_capacity(t.stab.len());
        for b in 0..4096{
            let bv=&self.tab[b];
            let z:[i8;128]=std::array::from_fn(|i|v[i]-bv[i]);
            let bn=(b as u32).count_ones();
            if bn>need{continue}
            for k in need.saturating_sub(5+bn)..=12.min(need-bn){
                let cnt=(need-bn-k) as usize;
                let shifts=&self.shifts[cnt];
                n.outer+=wlists[k as usize].len() as u64;
                'outer:for &c in &wlists[k as usize]{
                    let q=&self.tab[4096+c];
                    let [h,x,y,l]=deficits(&z,q);
                    if h>0||x.max(y).max(l)>cnt as i8||x+y+l>2*cnt as i8{continue}
                    let e=(b as u64)|((c as u64)<<12);
                    equal.clear();
                    for &j in &skip{
                        let u=act(e,&self.group[j].e);
                        if u<e{continue 'outer}
                        if u==e {equal.push(j)}
                    }
                    'shift:for &(u,allow) in shifts{
                        if allow[0]<x||allow[1]<y||allow[2]<l{continue}
                        let mut stab=1;
                        for &j in &equal{
                            let p=act(u,&self.group[j].h);
                            if p<u{continue 'shift}
                            if p==u{stab+=1}
                        }
                        let s=d | e<<16 | u<<40;
                        n.weights+=1;
                        for &(t,cap) in &self.guards{
                            if (t&s).count_ones()>cap{continue 'shift}
                        }
                        n.valid+=1;
                        assert_eq!(576%stab,0);
                        n.orbit+=576/stab;
                        n.digest=n.digest.wrapping_mul(0xba3ababb3984d831).wrapping_add(s);
                        if !emit(s){return n}
                    }
                }
            }
        }
        n
    }
}
pub fn summary(p:&Problem){
    let mut stats:BTreeMap<u32,usize>=BTreeMap::new();
    for t in &p.tiles{*stats.entry(t.d.count_ones()).or_default()+=1}
    println!("tiles {} {:?} guards {}",p.tiles.len(),stats,p.guards.len());
    println!("order {:?}",p.order);
}
