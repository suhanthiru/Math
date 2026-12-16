//! Exact second- and third-mode completion, with a fixed projected A list.
//! Every residual slice on B x C is constrained by the number of unassigned
//! terms that are active on that slice.
#![allow(dead_code)]
use crate::space::*;
use crate::solve::*;
use crate::line484::*;
#[derive(Copy,Clone)]
pub struct Set(pub [u64;8]);
const ALL:Set=Set([u64::MAX;8]);
pub const NONZERO:Set=Set([u64::MAX-1,u64::MAX,u64::MAX,u64::MAX,u64::MAX,u64::MAX,u64::MAX,u64::MAX]);
impl Set{
    #[inline(always)]
    pub fn intersect(&mut self,b:&Set){for j in 0..8 {self.0[j]&=b.0[j]}}
    #[inline(always)]
    pub fn nonempty(&self)->bool {self.0.iter().fold(0,|x,y|x|y)!=0}
    #[inline(always)]
    pub fn size(&self)->usize{self.0.iter().map(|x|x.count_ones() as usize).sum()}
    pub fn all(&self)->impl Iterator<Item=u16> + '_ {
        self.0.iter().enumerate().flat_map(|(i,&v)|{
            let mut a=v;std::iter::from_fn(move||if a==0{None}else{Some((64*i+bnext(&mut a)) as u16)})
        })
    }
    #[inline(always)]
    pub fn member(&self,b:u16)->bool{self.0[b as usize/64]>>(b%64)&1!=0}
}
pub struct Sym{
    pub l:[u16;512],pub r:[u16;512],
}
pub struct Data{
    pub root:Root, pub ker:Vec<Set>,pub pos:Vec<Set>,pub sym:Vec<Sym>,
    pub original:Vec<Eq>,pub plus_one:Vec<Eq>,pub sub:Vec<Vec<usize>>,
}
#[derive(Clone,Copy)]
pub struct Eq{
    pub val:Mat,pub rank:u8,
    pub b:Set,pub c:Set,pub inv:Mat,
}
impl Eq{
    // Right inverses on the column space and both subspace masks.
    pub fn make(m:Mat,ker:&[Set])->Eq{
        let mut inv=[0u16;9];
        let mut basis=[0u16;9];
        let mut c=ALL;
        let mut occ=0u16;
        for j in 0..9{
            let mut v=m[j];let mut u=1u16<<j;
            while v!=0{
                let h=v.ilog2() as usize;
                if basis[h]==0{basis[h]=v;inv[h]=u;occ|=1<<h;break}
                v^=basis[h];u^=inv[h];
            }
            if v==0{c.intersect(&ker[u as usize])}
        }
        // With low positions already solved, recover Inv(e_j) and
        // equations on the nonpivot bits of an arbitrary image vector.
        let mut b=ALL;
        if occ!=511{
            for j in 0..9{
                if occ>>j&1!=0{continue}
                let mut y=1usize<<j;
                for k in j+1..9 {y|=(parity(y&basis[k] as usize) as usize)<<k}
                b.intersect(&ker[y]);
            }
        }
        for j in 0..9{
            let mut t=basis[j]&((1<<j)-1)&occ;
            while t!=0{
                inv[j]^=inv[t.trailing_zeros() as usize];t&=t-1;
            }
        }
        Eq{val:m,rank:occ.count_ones() as u8,b,c,inv}
    }
    #[inline(always)]
    pub fn preim(&self,mut b:u16)->u16{
        let mut v=0;
        while b!=0{v^=self.inv[b.trailing_zeros() as usize];b&=b-1}
        v
    }
}
impl Data{
    pub fn new()->Data{Self::from_root(Root::new())}
    pub fn from_root(root:Root)->Data{
        let mut ker=vec![];let mut pos=vec![];
        for i in 0..512{
            let mut a=[0u64;8];for j in 0..512{a[j/64]|=(parity(i&j) as u64)<<(j%64)}
            pos.push(Set(a));ker.push(Set(a.map(|v|!v)))
        }
        let g=gl();let sym:Vec<Sym>=g.iter().filter(|&&s|s!=273).map(|&s|{
            let y=*g.iter().find(|&&v|mul(s,v)==273).unwrap();
            Sym{l:std::array::from_fn(|j|mul(j,s) as u16),r:std::array::from_fn(|j|mul(y,j) as u16)}
        }).collect();
        let original=root.cols.iter().map(|&m|Eq::make(m,&ker)).collect();
        let mut plus_one=Vec::with_capacity(128*root.pairs.len());let mut sub=vec![];
        for &(b,c) in &root.pairs{
            let p=prod(b,c);
            for m in &root.cols{plus_one.push(Eq::make(plus(m,&p),&ker))}
            sub.push((0..sym.len()).filter(|&i|sym[i].l[b as usize]==b&&sym[i].r[c as usize]==c).collect())
        }
        Data{root,ker,pos,sym,original,plus_one,sub}
    }
}
pub struct Frame<'a>{
    pub info:[&'a Eq;128],
    pub tight:u128,pub slack:u128,
    // Binary number of unassigned active terms by slice.
    pub count:[u128;5],
}
impl<'a> Frame<'a>{
    pub fn from_residual(d:&Data,m:u64,eq:&'a [Eq])->Frame<'a>{
        let info=std::array::from_fn(|j|&eq[j]);
        let mut v=Frame{info,tight:0,slack:0,count:d.root.add(m)};
        for j in 0..128{
            let x=v.value(j);
            let y=v.info[j].rank;
            assert!(x>=y);
            if x==y{v.tight|=1<<j}
            if x==y+1{v.slack|=1<<j}
        }
        v
    }
    pub fn fill(d:&'a Data,remaining:u64,p:usize,h:usize)->Frame<'a>{
        let active=d.root.active[p];
        let info=std::array::from_fn(|j|if active>>j&1==0{&d.original[j]}else{&d.plus_one[128*h+j]});
        let mut v=Frame{info,tight:0,slack:0,count:d.root.add(remaining)};
        for j in 0..128{
            let x=v.value(j);
            if x>=10{continue}
            let y=v.info[j].rank;
            assert!(x>=y);
            if x==y{v.tight|=1<<j}
            if x==y+1{v.slack|=1<<j}
        }
        v
    }
    #[inline(always)]
    fn value(&self,j:usize)->u8{let mut x=0u8;for k in 0..5{x|=(((self.count[k]>>j)&1) as u8)<<k}x}
    pub fn step<'b>(&'b self,d:&Data,p:usize,b:u16,c:u16,buf:&'b mut [Eq])->Frame<'b>{
        let mut t=d.root.active[p];
        let mut count=self.count;let mut borrow=t;
        for z in &mut count{let v=borrow & !*z;*z^=borrow;borrow=v}
        assert_eq!(borrow,0);
        let mut state=Frame{info:self.info,tight:self.tight&!t,slack:self.slack&!t,count};
        let prod=prod(b,c);
        for _ in 0..t.count_ones(){
            let j=pnext(&mut t);
            let m=plus(&self.info[j].val,&prod);
            let x=state.value(j);
            if x>=10{buf[j].val=m;continue}
            let h=Eq::make(m,&d.ker);
            assert!(h.rank<=x);
            if h.rank==x{state.tight|=1<<j}
            if h.rank+1==x{state.slack|=1<<j}
            buf[j]=h;
        }
        let mut t=d.root.active[p];
        while t!=0{let j=pnext(&mut t);state.info[j]=&buf[j]}
        state
    }
    fn candidates(&self,d:&Data,i:usize,cap:usize,out:&mut Vec<(u16,u16)>)->usize{
        out.clear();
        let t0=self.tight&d.root.active[i];let s0=self.slack&d.root.active[i];
        let mut bv=NONZERO;let mut cv=NONZERO;
        let mut t=t0;
        while t!=0{
            let e=self.info[pnext(&mut t)];
            bv.intersect(&e.b);cv.intersect(&e.c);
        }
        if !bv.nonempty()||!cv.nonempty(){return 0}
        let mut total=0;
        for b in bv.all(){
            let mut a=cv;
            let mut s=s0;
            while s!=0{
                let e=self.info[pnext(&mut s)];
                if !e.b.member(b){a.intersect(&e.c)}
            }
            if !a.nonempty(){continue}
            let mut t=t0;
            while t!=0{
                let e=self.info[pnext(&mut t)];
                let u=e.preim(b);
                a.intersect(&d.pos[u as usize]);
            }
            if !a.nonempty(){continue}
            total+=a.size();
            if total>=cap{return cap}
            out.extend(a.all().map(|c|(b,c)));
        }
        total
    }
    pub fn choose(&self,d:&Data,mut m:u64)->(usize,Vec<(u16,u16)>){
        let mut list=[0usize;20];let mut n=0;
        while m!=0{
            let i=bnext(&mut m);
            let mut x=d.root.active[i]&self.tight;
            let mut score=0usize;
            while x!=0{let e=self.info[pnext(&mut x)];score+=10+14*(9-e.rank as usize)}
            let mut x=d.root.active[i]&self.slack;
            while x!=0{let e=self.info[pnext(&mut x)];score+=2*(9-e.rank as usize)}
            list[n]=(score<<6)|i;n+=1;
        }
        let mut id=0;let mut best=261122;
        let mut v=Vec::new();let mut scratch=Vec::new();
        while n>0{
            let mut j=0;for i in 1..n{if list[i]>list[j]{j=i}}
            let i=list[j]&63;n-=1;list[j]=list[n];
            let z=self.candidates(d,i,best,&mut scratch);
            if z==0{return (i,Vec::new())}
            if z<best{
                id=i;best=z;std::mem::swap(&mut v,&mut scratch);
                if best==1{break}
            }
        }
        (id,v)
    }
}
#[derive(Default)]
pub struct Search{
    pub nodes:u64, pub limit:u64,pub depth:u32, pub pairs:[(u16,u16);32], pub tail:[(u16,u16);14],
    pub hist:[u64;21], pub sat:bool, pub stopped:bool, pub seen:u64,
}
impl Search{
    pub fn set(&mut self,i:usize,b:u16,c:u16){
        if i<32{self.pairs[i]=(b,c)}else{self.tail[i-32]=(b,c)}
    }
    pub fn get(&self,i:usize)->(u16,u16){if i<32{self.pairs[i]}else{self.tail[i-32]}}
    pub fn present(&self,m:u64)->Vec<(usize,u16,u16)>{
        order().iter().enumerate().filter_map(|(i,&x)|{
            let (b,c)=self.get(i);
            (m>>i&1!=0).then_some((x,b,c))
        }).collect()
    }
    pub fn check(&self,d:&Data,m:u64){
        for j in 0..128{
            let mut val=d.root.cols[j];
            for i in 0..46{if m>>i&1!=0&&d.root.active[i]>>j&1!=0{
                let (b,c)=self.get(i);assert!(b>0&&c>0);val=plus(&val,&prod(b,c))
            }}
            assert_eq!(val,[0;9]);
        }
    }
    pub fn visit(&mut self,d:&Data,f:&Frame,m:u64,stab:&[usize]){
        self.nodes+=1;
        if self.nodes>self.limit{self.stopped=true;return}
        let depth=R as u32-m.count_ones();
        self.depth=self.depth.max(depth);
        self.hist[depth as usize]+=1;
        if m==0 {self.sat=true;return}
        let (i,v)=f.choose(d,m);
        if v.is_empty(){return}
        let mut buf=vec![d.original[0];128];
        let mut hs=Vec::with_capacity(stab.len());
        'pair:for (b,c) in v{
            hs.clear();
            for &j in stab {
                let a=&d.sym[j];let im=(a.l[b as usize],a.r[c as usize]);
                if im<(b,c){continue 'pair}
                if im==(b,c){hs.push(j)}
            }
            self.set(i,b,c);
            self.seen=self.seen.wrapping_mul(1315423911)^(((i as u64)<<18)|(b as u64)<<9|c as u64);
            let g=f.step(d,i,b,c,&mut buf);
            self.visit(d,&g,m^(1<<i),&hs);
            if self.stopped||self.sat{return}
        }
    }
    pub fn solve(d:&Data,m:u64,limit:u64)->Self{
        let mut v=Search{limit,nodes:1,..Default::default()};
        v.hist[0]=1;
        let (t,s)=d.root.stat(m);
        let mut out=vec![];
        let (i,n)=d.root.select(m,t,s,&mut out);
        if n==0{return v}
        for (k,mut a) in out.into_iter().enumerate(){
            while a!=0{
                let h=k*64+bnext(&mut a);
                let (b,c)=d.root.pairs[h];v.set(i,b,c);
                v.seen=v.seen.wrapping_mul(1315423911)^(((i as u64)<<18)|(b as u64)<<9|c as u64);
                let next=m^(1<<i);
                let f=Frame::fill(d,next,i,h);
                v.visit(d,&f,next,&d.sub[h]);
                if v.stopped||v.sat{if v.sat{v.check(d,m)}return v}
            }
        }
        v
    }
}

#[cfg(test)] include!("knownpath.rs");





