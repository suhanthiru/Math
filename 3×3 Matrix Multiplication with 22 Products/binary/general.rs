//! Ordinary quotients at their published bound, using six elementary lifts.
#![allow(dead_code)]
use crate::space::*;
use crate::solve::*;
use crate::complete::*;
pub fn annihilator(id:usize)->Vec<usize>{
    let (k,_,d)=table()[id].clone();assert_eq!(k,id);
    reduce(&(1..512).filter(|&x|d.iter().all(|&p|!parity(p&x))).collect::<Vec<usize>>())
}
pub fn verified(id:usize)->usize{
    match id{375|399|403|405|409|452=>1,_=>0}
}
pub fn setup(b:&[usize],promotions:&[usize])->Quotient{
    let mut q=quotient(b);
    let raise=|i:usize|verified(i)+promotions.iter().filter(|&&j|i==j).count();
    q.lb+=raise(q.id);
    for f in &mut q.flats{
        f.lb+=raise(f.id);
        if f.pts.len()==1{q.plb[f.pts[0]]=f.lb}
    }
    q
}
pub fn fs(q:&Quotient)->Vec<usize>{
    let mut s:Vec<_>=(0..512).filter(|&x|q.base.iter().all(|&b|!parity(x&b))).collect();
    assert_eq!(s.len(),q.points.len()+1);assert!(s.len()<=128);
    s.resize(128,0);s
}
pub struct Saved{pub d:Data,pub active:Vec<u128>}
impl Saved{
    pub fn new(q:&Quotient)->Saved{
        let forms=fs(q);
        let active=q.points.iter().map(|&p|forms.iter().enumerate()
            .map(|(j,&x)|(parity(p&x) as u128)<<j).sum()).collect();
        let d=Data::from_root(Root::for_forms(forms));Saved{d,active}
    }
    pub fn fill(&mut self,f:&[usize])->u64{
        assert!(f.len()<=20);
        for (j,&p) in f.iter().enumerate(){self.d.root.active[j]=self.active[p]}
        (1u64<<f.len())-1
    }
    pub fn solve(&mut self,f:&[usize],limit:u64)->Search{
        let m=self.fill(f);
        Search::solve(&self.d,m,limit)
    }
    pub fn read(&self,q:&Quotient,f:&[usize],v:&Search)->Vec<(usize,u16,u16)>{
        f.iter().enumerate().map(|(i,&p)|{let (b,c)=v.get(i);(q.points[p],b,c)}).collect()
    }
}
pub struct Small{
    pub r:usize,pub indices:Vec<usize>,pub cap:Vec<u8>,
    pub inc:Vec<Vec<usize>>,pub slack:Vec<u8>,pub pos:Vec<Vec<usize>>,pub masks:Vec<u64>,
    pub tail:Vec<usize>,pub fields:Vec<(usize,u8)>,
    pub group:Vec<Vec<usize>>,
    pub nodes:u64,pub raw:u64,pub canon:u64,pub digest:u64,pub stop:bool,
}
impl Small{
    pub fn new(q:&Quotient)->Self{
        let mut indices:Vec<_>=(0..q.points.len()).filter(|&i|q.plb[i]<q.lb).collect();
        let low=q.low();
        indices.sort_by_key(|&i|(q.plb[i],low[i],i));
        assert!(indices.len()<=63);
        let cap:Vec<u8>=indices.iter().map(|&i|(q.lb-q.plb[i])as u8).collect();
        let mut tail:Vec<usize>=vec![0;cap.len()+1];
        for j in (0..cap.len()).rev(){tail[j]=tail[j+1]+cap[j] as usize}
        let mut inc=vec![vec![];indices.len()];
        let mut slack=vec![];let mut masks=vec![];let mut pos=vec![];
        let mut fields=vec![];
        for (c,v)in thin(q,q.lb,3){
            let mut z=0u64;let mut ps=vec![];
            for (i,x) in indices.iter().enumerate(){if v.contains(x){
                inc[i].push(slack.len());ps.push(i);z|=1<<i
            }}
            masks.push(z);pos.push(ps);
            if z.count_ones()>4{fields.push((slack.len(),c as u8))}
            slack.push(c as u8)
        }
        let mut group=vec![];
        for p in &q.stab{
            let mut g=vec![0;indices.len()];
            for (j,&i)in indices.iter().enumerate(){
                let h=p[i];g[indices.iter().position(|&y|y==h).unwrap()]=j
            }
            if g.iter().enumerate().any(|(i,&x)|i!=x){group.push(g)}
        }
        Small{r:q.lb,indices,cap,inc,slack,pos,masks,tail,fields,group,nodes:0,raw:0,canon:0,digest:0,stop:false}
    }
    pub fn run<F:FnMut(u64,&[usize])->bool>(&mut self,mut f:F){
        let mut weights=vec![0;self.cap.len()];let mut vals=Vec::with_capacity(self.r);
        self.branch(0,self.r,&mut weights,&mut vals,&mut f);
    }
    fn branch<F:FnMut(u64,&[usize])->bool>(&mut self,j:usize,r:usize,w:&mut[u8],vals:&mut Vec<usize>,f:&mut F){
        self.nodes+=1;
        if r==0{
            self.raw+=1;
            for g in &self.group{
                for (i,&u) in g.iter().enumerate(){
                    if w[u]>w[i]{return}
                    if w[u]<w[i]{break}
                }
            }
            self.canon+=1;
            self.digest=self.digest.wrapping_mul(0xc22b98d17525)^vals.iter().fold(0u64,|x,&y|x.wrapping_mul(131)+y as u64);
            self.stop=!f(self.canon,vals);
            return
        }
        if self.tail[j]<r{return}
        // At most the remaining capacities of future points not in F can
        // be spent outside F. Spending more inside would overflow F.
        if j>=self.cap.len()/3&&j%3==0{
            let mut avail=0;
            for i in j..self.cap.len(){
                let mut v=self.cap[i] as usize;
                for &h in &self.inc[i]{v=v.min(self.slack[h] as usize);if v==0{break}}
                avail+=v;
                if avail>=r{break}
            }
            if avail<r{return}
        }
        let mut max=self.cap[j].min(r as u8);
        for &h in &self.inc[j]{max=max.min(self.slack[h]);if max==0{break}}
        let min=r.saturating_sub(self.tail[j+1]) as u8;
        for k in (min..=max).rev(){
            w[j]=k;
            if k>0{
                for &h in &self.inc[j]{self.slack[h]-=k}
                for _ in 0..k{vals.push(self.indices[j])}
            }
            self.branch(j+1,r-k as usize,w,vals,f);
            if k>0{
                for &h in &self.inc[j]{self.slack[h]+=k}
                vals.truncate(vals.len()-k as usize);
            }
            w[j]=0;
            if self.stop{break}
        }
    }
}
