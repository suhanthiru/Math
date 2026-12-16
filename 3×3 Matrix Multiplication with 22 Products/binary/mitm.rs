//! Direct profile enumeration by a split into front, middle and tail.
//! Every filter is either an explicit capacity or a symmetry of the case.
//! For a fixed tail cardinality, store exact bit sets by residual capacity.
#![allow(dead_code)]
use crate::plan::*;

fn probability(n:usize,r:usize,b:usize,t:usize)->f64{
    ((t+1)..=b.min(r)).map(|j|combinations(b,j)*combinations(n-b,r-j)).sum::<f64>()/combinations(n,r)
}
#[derive(Clone,Copy,Default)]
pub struct Rule{pub mask:u64,pub cap:u32,pub base:usize}
#[derive(Clone,Copy,Default)]
pub struct Bound{pub row:usize,pub survive:u32}
pub struct List{
    pub tails:Vec<u64>,pub rules:Vec<Rule>, pub offsets:Vec<Bound>,pub matrix:Vec<u64>,pub stride:usize,
}
impl List{
    pub fn empty()->List{List{tails:vec![],rules:vec![],offsets:vec![],matrix:vec![],stride:0}}
    pub fn init(&mut self,c:&Case,tmask:u64,sz:usize,filters:usize){
        let n=self.tails.len();
        if n==0{return}
        let step=n.div_ceil(64);
        self.stride=step;
        self.matrix=vec![u64::MAX;step];
        if n%64!=0{self.matrix[step-1]=(1u64<<(n%64))-1}
        let pa=c.size-sz;
        let front_n=c.low.len()-tmask.count_ones() as usize;
        for &(full,cap)in &c.guards{
            if self.rules.len()>=filters{break}
            let m=full&tmask;let h=full&!tmask;
            let g=m.count_ones()as usize;
            let max=g.min(sz).min(cap as usize);
            if h==0||max+(pa.min(h.count_ones()as usize))<cap as usize {continue}
            let y=h.count_ones()as usize;
            if sz.saturating_sub(tmask.count_ones()as usize-g)+pa.saturating_sub(front_n-y)>cap as usize{
                self.tails.clear();return
            }
            let base=self.offsets.len();
            self.rules.push(Rule{mask:h,cap,base});
            let last=self.matrix.len();
            self.matrix.resize(last+step*(max+1),0);
            for (i,&p)in self.tails.iter().enumerate(){
                let v=(m&p).count_ones()as usize;
                if v<=max{self.matrix[last+step*v+i/64]|=1<<(i%64)}
            }
            let mut cnts=vec![];
            for i in 0..=max{
                let u=last+step*i;
                if i>0{for j in 0..step{self.matrix[u+j]|=self.matrix[u+j-step]}}
                cnts.push(Bound{row:u,survive:self.matrix[u..u+step].iter().map(|x|x.count_ones()).sum()})
            }
            for v in 0..=cap as usize{
                let r=cap as usize-v;
                self.offsets.push(if r<=max{cnts[r]}else{Bound{row:0,survive:n as u32}});
            }
        }
    }
}
pub struct Front{pub value:u64,pub live:Vec<usize>}
pub struct Plan{
    pub case:Case,pub front:Vec<Front>,pub mid:Vec<Vec<u64>>,pub lists:Vec<List>,pub front_bits:usize,
    pub tail_bits:usize,pub short:Vec<(u64,u32)>,pub forbid:Vec<u64>,
}
#[derive(Clone,Debug,Default)]
pub struct Stats{
    pub prefixes:u64,pub potential:u64,pub active:u64,pub valid:u64,pub orbit:u64,pub digest:u64,pub stopped:bool,
}
impl Stats{
    pub fn merge(&mut self,r:&Stats){
        self.prefixes+=r.prefixes;self.potential+=r.potential;self.active+=r.active;self.valid+=r.valid;
        self.orbit+=r.orbit;self.digest^=r.digest;self.stopped|=r.stopped
    }
}
#[inline(always)]
fn okay(m:u64,gs:&[(u64,u32)])->bool{
    for &(z,c) in gs{if (z&m).count_ones()>c{return false}}
    true
}
fn hash(mut z:u64)->u64{
    z=z.wrapping_add(0x9e3779b97f4a7c15);z=(z^(z>>30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z=(z^(z>>27)).wrapping_mul(0x94d049bb133111eb);z^(z>>31)
}
impl Plan{
    pub fn prepare(input:&Case,tail:usize,filters:usize)->Plan{
        let n=input.low.len();
        assert!(n<=57&&filters<=512);
        let (mut c,mut k)=input.order();
        if k==0||k<n.saturating_sub(tail+15){
            // A partial image may be used even when the prefix is not an
            // invariant set, provided *all* maps are tried at the leaf.
            k=19.min(n);
        }
        k=k.min(21);
        let t=tail.min(n-k);
        let b=n-k-t;
        assert!(t<=23&&b<=24);
        let tf=(1u64<<t)-1;let shift=b+t;
        let clear=(1u64<<shift)-1;
        let mut probs=[[None;21];64];
        let mut gv:Vec<_>=c.guards.iter().map(|&(m,l)|{
            let z=m.count_ones()as usize;
            let p=*probs[z][l as usize].get_or_insert_with(||probability(n,c.size,z,l as usize));
            let scale=-p;
            (scale,m,l)
        }).collect();
        gv.sort_by(|a,b|a.partial_cmp(b).unwrap());c.guards=gv.iter().map(|&(_,m,l)|(m,l)).collect();
        let mut short=vec![];let mut forbid=vec![0u64;n];
        for &(m,l)in &c.guards{
            if l==1{for i in bits(m){forbid[i]|=m&!(1<<i)}}
            if l<=3||short.len()<12{short.push((m,l))}
        }
        let frontcheck:Vec<_>=c.guards.iter().filter(|&&(z,v)|(z&!clear).count_ones()>v).copied().collect();
        let mut stable=vec![true;c.group.len()];
        for (i,g)in c.group.iter().enumerate(){
            if act(clear,g)!=clear{stable[i]=false}
        }
        let mut front=vec![];
        'seed:for x in 0u64..(1<<k){
            let z=x.count_ones()as usize;
            if z>c.size||z+shift<c.size{continue}
            let val=x<<shift;
            if !okay(val,&frontcheck){continue}
            let mut live=vec![];
            for (i,g)in c.group.iter().enumerate(){
                let y=act(val,g)&!clear;
                if y>val{continue 'seed}
                if y==val|| !stable[i] {live.push(i)}
            }
            front.push(Front{value:val,live})
        }
        let mut mid=vec![vec![];b+1];
        let center_mask=clear&!tf;
        let midcheck:Vec<_>=c.guards.iter().filter(|&&(v,c)|(v&center_mask).count_ones()>c).copied().collect();
        for x in 0u64..(1<<b){
            if okay(x<<t,&midcheck){mid[x.count_ones()as usize].push(x<<t)}
        }
        let mut lists:Vec<_>=(0..=t).map(|_|List::empty()).collect();
        let tcheck:Vec<_>=c.guards.iter().filter(|&&(v,c)|(v&tf).count_ones()>c).copied().collect();
        for x in 0u64..=tf{
            let r=x.count_ones()as usize;
            if r<=c.size&&r+n-t>=c.size&&okay(x,&tcheck){lists[r].tails.push(x)}
        }
        for (r,l)in lists.iter_mut().enumerate(){l.init(&c,tf,r,filters)}
        Plan{case:c,front,mid,lists,tail_bits:t,front_bits:k,short,forbid}
    }
    #[inline]
    fn candidate<F:FnMut(u64)->bool>(&self,u:u64,live:&[usize],res:&mut Stats,emit:&mut F){
        res.active+=1;
        if !okay(u,&self.case.guards){return}
        let mut stab=0;
        if live.len()==1{stab=1}
        else{
            for &j in live{
                let y=act(u,&self.case.group[j]);
                if y>u{return}
                if y==u{stab+=1}
            }
        }
        assert_eq!(self.case.group.len()%stab,0);
        res.orbit+=(self.case.group.len()/stab) as u64;
        res.valid+=1;res.digest^=hash(u);
        if !emit(u){res.stopped=true}
    }
    #[inline]
    fn tail<F:FnMut(u64)->bool>(&self,s:u64,list:&List,live:&[usize],res:&mut Stats,emit:&mut F){
        if list.tails.is_empty(){return}
        res.prefixes+=1;res.potential+=list.tails.len()as u64;
        let mut rows=[0usize;512];
        let mut size=0usize;let n=list.tails.len() as u32;
        let mut best=n;
        for r in &list.rules{
            let v=(s&r.mask).count_ones();
            if v>r.cap{return}
            let e=list.offsets[r.base+v as usize];
            if e.survive==0{return}
            if e.survive==n{continue}
            if e.survive<best{
                best=e.survive;
                rows[size]=rows[0];rows[0]=e.row;
            }else{rows[size]=e.row}
            size+=1
        }
        let m=&list.matrix;
        'stripe:for j in 0..list.stride{
            let mut z=m[j+rows[0]];
            for &offset in &rows[1..size.max(1)]{
                if z==0 {continue 'stripe}
                z&=m[j+offset]
            }
            while z!=0{
                let u=s|list.tails[64*j+z.trailing_zeros()as usize];z&=z-1;
                self.candidate(u,live,res,emit);
                if res.stopped{return}
            }
        }
    }
    pub fn enumerate<F:FnMut(u64)->bool>(&self,skip:usize,stride:usize,count:usize,mut emit:F)->Stats{
        let mut res=Stats::default();
        for row in self.front.iter().skip(skip).step_by(stride).take(count){
            let s=row.value;let need=self.case.size-s.count_ones()as usize;
            let mut bad=0;
            for j in bits(s){bad|=self.forbid[j]}
            for v in need.saturating_sub(self.tail_bits)..=need.min(self.mid.len()-1){
                let list=&self.lists[need-v];
                if list.tails.is_empty(){continue}
                for &m in &self.mid[v]{
                    if m&bad!=0{continue}
                    let w=s|m;
                    if !okay(w,&self.short){continue}
                    self.tail(w,list,&row.live,&mut res,&mut emit);
                    if res.stopped{return res}
                }
            }
        }
        res
    }
}

