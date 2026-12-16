//! Resolve the 15 nonzero cosets, with two extra copies of the first,
//! in classes 210 and 240. All linear algebra is over F2.
mod space;mod line484;mod solve;mod complete;mod general;
use space::*;use complete::*;use solve::*;
use std::collections::HashSet;
type Col=[u16;3];
fn enc(b:Col)->u32 {((b[0]as u32)<<18)|((b[1]as u32)<<9)|b[2]as u32}
fn reduced([x,y,z]:Col)->Col{
    let mut r=[0u16;9];let mut occ=0u16;
    for mut v in [x,y,z]{
        loop{
            let h=v.ilog2()as usize;
            if r[h]==0{r[h]=v;occ|=1<<h;break}
            v^=r[h];
        }
    }
    let mut b=[0u16;3];
    for j in 0..3{
        let i=occ.trailing_zeros()as usize;occ&=occ-1;
        let mut v=r[i];
        for q in 0..j{if v>>b[q].ilog2()&1==1{v^=b[q]}}
        b[j]=v
    }
    b
}
fn grass(d:&Data)->Vec<Col>{
    let mut seen=HashSet::new();let mut result=vec![];let mut count=0;
    for x in 1..128u16{
        let p=1<<x.ilog2();
        for y in p*2..256u16{
            if y&p!=0{continue}
            let r=1<<y.ilog2();
            for z in r*2..512u16{
                if z&(p|r)!=0{continue}
                count+=1;
                let b=[x,y,z];
                if !seen.insert(enc(b)){continue}
                assert_eq!(b,reduced(b));
                result.push(b);
                for g in &d.sym{seen.insert(enc(reduced(b.map(|v|g.l[v as usize]))));}
            }
        }
    }
    assert_eq!(count,788035);assert_eq!(seen.len(),count);
    result
}
#[derive(Clone,Copy,Default)]
struct Partial{p:[u16;9],rank:u8}
impl Partial{
    fn constrain(&mut self,x:u16,y:u16)->bool{
        let mut a=(x<<3)|y;
        while a>=8{
            let i=a.ilog2()as usize-3;
            if self.p[i]==0{self.p[i]=a;self.rank+=1;return true}
            a^=self.p[i]
        }
        a==0
    }
    fn matrix(&self)->Col{
        assert_eq!(self.rank,9);
        let mut v=[0u16;9];let mut c=[0;3];
        for i in 0..9{
            let mut s=(self.p[i]>>3)&((1<<i)-1);
            v[i]=self.p[i]&7;
            while s!=0{v[i]^=v[s.trailing_zeros()as usize];s&=s-1}
            for j in 0..3{c[j]|=(v[i]>>j&1)<<i}
        }
        c
    }
}
#[derive(Default,Debug)]
struct Stat{
    spaces:u64,visits:u64,full:u64,ok:u64,pairs:u64,open:u64,sat:u64,digest:u64,
}
fn colmap(b:Col)->[u16;8]{
    let [x,y,z]=b;[0,x,y,x^y,z,z^x,z^y,z^y^x]
}
struct Job<'a>{
    d:&'a Data,q:&'a Quotient,sv:&'a [usize],cs:&'a [[u16;8]],b:Col,seen:HashSet<u32>,st:&'a mut Stat,limit:u64
}
const LINES:[(usize,usize);7]=[(1,2),(1,4),(1,6),(2,4),(2,5),(3,4),(3,5)];
impl Job<'_>{
    fn visit(&mut self,level:usize,a:Partial){
        self.st.visits+=1;
        if a.rank==9{
            self.emit(a.matrix());return
        }
        if level==self.cs.len(){
            let i=a.p.iter().position(|&v|v==0).unwrap();
            for z in 0..8{let mut row=a;assert!(row.constrain(1<<i,z));self.visit(level,row)}
            return
        }
        let imgs=&self.cs[level];
        let mut next=[a;7];let mut count=0;
        for &(u,v) in &LINES{
            let mut e=a;
            if !e.constrain(imgs[u],u as u16)||!e.constrain(imgs[v],v as u16){continue}
            if e.rank==a.rank{self.visit(level+1,e);return}
            // If a pair of constraints added only one dimension, different
            // choices can describe exactly the same partial map.
            if e.rank==a.rank+1&&next[..count].iter().any(|z|z.p==e.p){continue}
            next[count]=e;count+=1;
        }
        for v in &next[..count]{self.visit(level+1,*v)}
    }
    fn emit(&mut self,c:Col){
        if colmap(c)[1..].contains(&0){return}
        self.st.full+=1;
        // Verify the nullity test, also for slices that were not used in
        // generating the constraints because the map was already full.
        for l in self.cs{
            let mut mask=0;
            for (i,&x) in l.iter().enumerate().skip(1){
                let y=(parity((x&c[0])as usize)as usize)+2*(parity((x&c[1])as usize)as usize)+4*(parity((x&c[2])as usize)as usize);
                if y==i{mask+=1}
            }
            if mask<3{return}
        }
        if !self.seen.insert(enc(c)){return}
        let mut p=[0;9];
        for j in 0..3{p=plus(&p,&prod(self.b[j],c[j]))}
        assert_eq!(mrank(&p),3);
        let mut eq=self.d.original.clone();
        for &j in self.sv{
            let m=plus(&eq[j].val,&p);
            if mrank(&m)>7{return}
            eq[j]=Eq::make(m,&self.d.ker);
        }
        self.st.ok+=1;
        let rem=(1<<14)-1;
        let f=Frame::from_residual(self.d,rem,&eq);
        let mut v=Search{limit:self.limit,..Default::default()};
        v.visit(self.d,&f,rem,&[]);
        self.st.pairs+=v.nodes;
        self.st.digest=self.st.digest.wrapping_mul(1300493)^v.seen^enc(c)as u64^((enc(self.b) as u64)<<27);
        if v.stopped{self.st.open+=1;if self.st.open<4{println!("open {:?} {:?}",self.b,c)}}
        if v.sat{
            self.st.sat+=1;
            let mut terms:Vec<_>=(0..14).map(|i|{let(u,w)=v.get(i);(self.q.points[i+1],u,w)}).collect();
            terms.extend((0..3).map(|j|(self.q.points[0],self.b[j],c[j])));
            println!("witness {:?}",terms)
        }
    }
}
fn main(){
    let a:Vec<usize>=std::env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    let start=std::time::Instant::now();let q=general::setup(&general::annihilator(a[0]),&[]);
    assert!(q.points.len()==15&&q.lb==17);
    let mut tab=general::Saved::new(&q);
    tab.fill(&(1..15).collect::<Vec<_>>());
    let fs=general::fs(&q);
    let sv:Vec<_>=(1..16).filter(|&i|parity(fs[i]&q.points[0])).collect();
    let inv:Vec<_>=sv.iter().copied().filter(|&i|rank(fs[i])==3).collect();
    assert_eq!(sv.len(),8);assert!(inv.len()>=6);
    let mut st=Stat::default();let d=&tab.d;let reps=grass(d);
    println!("id {} p {} spaces {} inverted {} {:?}",a[0],q.points[0],reps.len(),inv.len(),start.elapsed());
    for &b in reps.iter().skip(a[1]).take(a[2]){
        let mut cs=vec![];
        for &i in &inv{cs.push(colmap(b.map(|x|d.original[i].preim(x))))}
        let mut job=Job{d,q:&q,sv:&sv,cs:&cs,b,seen:HashSet::new(),st:&mut st,limit:a[3]as u64};
        job.visit(0,Partial::default());
        st.spaces+=1;
        if st.spaces%500==0{println!("{} {} {} {:?}",st.spaces,st.ok,st.pairs,start.elapsed())}
        if st.sat>0{break}
    }
    println!("{:?} {:?}",st,start.elapsed())
}

