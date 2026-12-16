//! Pair completion for an eight-dimensional quotient. The 256 dual
//! vectors are split into two banks of 128, with no omitted slice.
//! A projection to the 512 possible ordinary products b*c is only
//! used as a necessary-condition test before exact pair enumeration.
#![allow(dead_code)]
use crate::space::*;
use crate::complete::*;
use crate::solve::*;
use std::collections::BTreeSet;
pub const ALL21:u64=(1<<21)-1;
pub type Triples=Vec<(usize,u16,u16)>;
#[derive(Debug,Clone,Copy,Default)]
pub struct Expect{pub first:u64,pub second:u64,pub other:u64,pub nodes:u64,pub stopped:u64,pub yes:u64,pub digest:u64}
pub struct Wide{
    contract:crate::contract::Contract,
    pub cuts:u64,pub domain:[Set;21],
    pub d:[Data;2],
    pub active:Vec<[u128;2]>,
    pub tight:[[Set;128];2],pub slack:[[Set;128];2],
    pub hist:Expect,
}
fn image(p:&[(u16,u16)],v:&[u64])->Set{
    let mut t=Set([0;8]);
    for (i,&(b,c))in p.iter().enumerate(){
        if v[i/64]>>(i%64)&1!=0{
            let z=mul(b as usize,c as usize);
            t.0[z/64]|=1<<(z%64);
        }
    }t
}
impl Wide{
    pub fn new(q:&Quotient)->Self{
        let forms:Vec<usize>=(0..512).filter(|&x|q.base.iter().all(|&a|!parity(a&x))).collect();
        assert_eq!(forms.len(),256);
        let active=q.points.iter().map(|&a|std::array::from_fn(|h|
            (0..128).fold(0u128,|z,i|z|((parity(a&forms[128*h+i])as u128)<<i)))).collect();
        let d:[Data;2]=std::array::from_fn(|h|Data::from_root(Root::for_forms(forms[h*128..(h+1)*128].to_vec())));
        assert_eq!(d[0].root.pairs,d[1].root.pairs);
        let tight=std::array::from_fn(|h|std::array::from_fn(|i|image(&d[h].root.pairs,&d[h].root.ti[i])));
        let slack=std::array::from_fn(|h|std::array::from_fn(|i|image(&d[h].root.pairs,&d[h].root.sl[i])));
        Wide{d,active,tight,slack,hist:Expect::default(),contract:crate::contract::Contract::new(q),cuts:0,domain:[Set([0;8]);21]}
    }
    pub fn set(&mut self,f:&[usize]){
        assert_eq!(f.len(),21);
        for (j,&v) in f.iter().enumerate(){for h in 0..2{self.d[h].root.active[j]=self.active[v][h]}}
    }
    // bit-sliced comparison of counts against 3,6,9.
    #[inline(always)]
    pub fn flags(root:&Root)->Option<(u128,u128)>{
        let [a,b,c,d,e]=root.add(ALL21);
        let [_,f,g,h]=root.masks;
        let too_few=(!e)&((f&!d&!c&!(a&b))|(g&!d&!(b&c))|(h&(!d|!(a|b|c))));
        if too_few!=0{return None}
        let t=((f& a& b&!c&!d)|(g&!a& b&c&!d)|(h& a&!b&!c& d))&!e;
        let s=((f&!a&!b& c&!d)|(g& a& b&c&!d))&!e;
        Some((t,s))
    }
    pub fn root(&mut self,f:&[usize],out:&mut [u64;64])->Option<(usize,usize)>{
        let mut fl=[(0,0);2];
        for h in 0..2{
            match Self::flags(&self.d[h].root){None=>{self.hist.first+=1;return None},Some(v)=>fl[h]=v}
        }
        // Smaller image sets tend to yield short exact pair lists.
        let mut ix=[0usize;21];
        for i in 0..21{
            let mut v=Set([u64::MAX;8]);let mut n=0;
            for h in 0..2{
                let p=self.d[h].root.active[i];
                let mut t=fl[h].0&p;let mut s=fl[h].1&p;
                n+=t.count_ones()+s.count_ones();
                while t!=0{v.intersect(&self.tight[h][pnext(&mut t)])}
                while s!=0{v.intersect(&self.slack[h][pnext(&mut s)])}
            }
            if !v.nonempty(){self.hist.second+=1;return None}
            self.domain[i]=v;
            ix[i]=((v.size()*256+256-n as usize)<<5)|i;
        }
        if !self.contract.test(f,&self.domain){self.cuts+=1;return None}
        let mut best=usize::MAX;let mut bn=usize::MAX;
        let blocks=self.d[0].root.all.len();assert!(blocks<=64);
        let mut scratch=[0u64;64];
        for j in 0..21{
            let mut k=j;for p in j+1..21{if ix[p]<ix[k]{k=p}}
            ix.swap(j,k);let i=ix[j]&31;
            scratch[..blocks].copy_from_slice(&self.d[0].root.all);
            for h in 0..2{
                let r=&self.d[h].root;
                let mut t=fl[h].0&r.active[i];let mut s=fl[h].1&r.active[i];
                while t!=0{for (v,&w)in scratch[..blocks].iter_mut().zip(&r.ti[pnext(&mut t)]){*v&=w}}
                while s!=0{for (v,&w)in scratch[..blocks].iter_mut().zip(&r.sl[pnext(&mut s)]){*v&=w}}
            }
            let cnt=scratch[..blocks].iter().map(|x|x.count_ones()as usize).sum();
            if cnt==0{self.hist.other+=1;return None}
            if cnt<bn{best=i;bn=cnt;out[..blocks].copy_from_slice(&scratch[..blocks]);if cnt==1{break}}
        }
        Some((best,blocks))
    }
    pub fn solve(&mut self,q:&Quotient,f:&[usize],limit:u64,all:bool)->Run{
        self.set(f);
        let mut r=Run{limit,nodes:1,all,..Run::default()};
        let mut trial=[0u64;64];
        if let Some((i,n))=self.root(f,&mut trial){
            'outer:for (k,mut mask) in trial[..n].iter().copied().enumerate(){
                while mask!=0{
                    let j=64*k+bnext(&mut mask);
                    let(b,c)=self.d[0].root.pairs[j];r.pairs[i]=(b,c);
                    let left=ALL21^(1<<i);
                    let x=std::array::from_fn(|h|Frame::fill(&self.d[h],left,i,j));
                    r.visit(q,f,&self.d,&x,left,&self.d[0].sub[j]);
                    if r.done(){break 'outer}
                }
            }
        }
        self.hist.nodes+=r.nodes;self.hist.stopped+=r.stop as u64;self.hist.yes+=(!r.found.is_empty())as u64;
        self.hist.digest=self.hist.digest.wrapping_mul(0x13182154fb)^r.nodes^r.digest;
        r
    }
}

#[derive(Default)]
pub struct Run{
    pub nodes:u64,pub limit:u64,pub stop:bool,pub all:bool,
    pub pairs:[(u16,u16);21],pub digest:u64,pub depth:u32,
    pub found:BTreeSet<Triples>,
}
pub fn candidates(d:&[Data;2],x:&[Frame;2],i:usize,cap:usize,out:&mut Vec<(u16,u16)>)->usize{
    out.clear();
    let mut p=NONZERO;let mut v=NONZERO;
    let mut ti=[0u128;2];let mut sl=[0u128;2];
    for h in 0..2{
        let a=d[h].root.active[i];
        ti[h]=a&x[h].tight;sl[h]=a&x[h].slack;
        let mut t=ti[h];
        while t!=0{
            let e=x[h].info[pnext(&mut t)];
            p.intersect(&e.b);v.intersect(&e.c);
        }
    }
    if !p.nonempty()||!v.nonempty(){return 0}
    let mut total=0;
    'bs:for b in p.all(){
        let mut a=v;
        for h in 0..2{
            let mut s=sl[h];
            while s!=0{
                let e=x[h].info[pnext(&mut s)];
                if !e.b.member(b){a.intersect(&e.c)}
            }
            if !a.nonempty(){continue 'bs}
            let mut t=ti[h];
            while t!=0{
                let e=x[h].info[pnext(&mut t)];
                a.intersect(&d[h].pos[e.preim(b)as usize]);
            }
            if !a.nonempty(){continue 'bs}
        }
        total+=a.size();if total>=cap{return cap}
        out.extend(a.all().map(|c|(b,c)));
    }
    total
}
pub fn choose(d:&[Data;2],x:&[Frame;2],mut rem:u64)->(usize,Vec<(u16,u16)>){
    let mut ix=[0usize;21];let mut n=0;
    while rem!=0{
        let i=bnext(&mut rem);let mut score=0;
        for h in 0..2{
            let a=d[h].root.active[i];
            let mut t=a&x[h].tight;let mut s=a&x[h].slack;
            while t!=0{score+=10+14*(9-x[h].info[pnext(&mut t)].rank as usize)}
            while s!=0{score+=2*(9-x[h].info[pnext(&mut s)].rank as usize)}
        }
        ix[n]=score<<5|i;n+=1;
    }
    let mut id=0;let mut best=261122;
    let mut list=Vec::new();let mut scratch=Vec::new();
    while n>0{
        let mut j=0;for k in 1..n{if ix[k]>ix[j]{j=k}}
        let i=ix[j]&31;n-=1;ix[j]=ix[n];
        let z=candidates(d,x,i,best,&mut scratch);
        if z==0{return (i,Vec::new())}
        if z<best{id=i;best=z;std::mem::swap(&mut list,&mut scratch);if z==1{break}}
    }
    (id,list)
}
impl Run{
    pub fn done(&self)->bool{self.stop||(!self.all&&!self.found.is_empty())}
    pub fn visit(&mut self,q:&Quotient,f:&[usize],d:&[Data;2],x:&[Frame;2],m:u64,stab:&[usize]){
        self.nodes+=1;
        if self.nodes>self.limit{self.stop=true;return}
        self.depth=self.depth.max(21-m.count_ones());
        if m==0{
            for j in 0..256{
                let r=&d[j/128].root;let mut mt=r.cols[j%128];
                for i in 0..21{
                    if r.active[i]>>(j%128)&1!=0{let(b,c)=self.pairs[i];mt=plus(&mt,&prod(b,c))}
                }
                assert_eq!(mt,[0;9]);
            }
            let mut s=(0..21).map(|i|{let(b,c)=self.pairs[i];(q.points[f[i]],b,c)}).collect::<Triples>();
            s.sort_unstable();self.found.insert(s);return
        }
        let (i,pairs)=choose(d,x,m);
        if pairs.is_empty(){return}
        let mut buf0=vec![d[0].original[0];128];let mut buf1=vec![d[1].original[0];128];
        let mut hs=Vec::new();
        'each:for(b,c)in pairs{
            hs.clear();
            for &j in stab{
                let g=&d[0].sym[j];
                let y=(g.l[b as usize],g.r[c as usize]);
                if y<(b,c){continue 'each}
                if y==(b,c){hs.push(j)}
            }
            self.pairs[i]=(b,c);
            self.digest=self.digest.wrapping_mul(1315423911)^(((i as u64)<<18)|(b as u64)<<9|c as u64);
            let y=[x[0].step(&d[0],i,b,c,&mut buf0),x[1].step(&d[1],i,b,c,&mut buf1)];
            self.visit(q,f,d,&y,m^(1<<i),&hs);if self.done(){break}
        }
    }
}

