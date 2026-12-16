//! Integer proof of the two binary partitions theorem. No file inputs.
//! Compile with rustc --edition 2021 -C overflow-checks=yes -O.
//! Units of 2^-44, with i128 products rounded outwards.
use std::ops::{Add,Sub,Mul};
type Z=i64;
const S:Z=1<<44;
const MASK: i128=(S-1) as i128;
#[inline(always)]
fn mul(a:Z,b:Z)->Z {((a as i128*b as i128)>>44).try_into().unwrap()}
#[inline(always)]
fn top(a:Z,b:Z)->Z {((a as i128*b as i128+MASK)>>44).try_into().unwrap()}
#[inline(always)]
fn ratio(a:Z,b:Z)->Z {
    assert!(b>0);
    ((a as i128*S as i128).div_euclid(b as i128)).try_into().unwrap()
}
#[inline(always)]
fn ceil(a:Z,b:Z)->Z {-ratio(-a,b)}
#[derive(Clone,Copy,Debug)]
struct Pair(Z,Z);
const ONE:Pair=Pair(S,S);
const TWO:Pair=Pair(S*2,S*2);
const UNIT:Pair=Pair(0,S);
fn exact(x:Z)->Pair {Pair(x,x)}
impl Pair {
    fn intersect(self,y:Pair)->Pair {
        let a=self.0.max(y.0);let b=self.1.min(y.1);
        assert!(a<=b); Pair(a,b)
    }
    fn split(self)->[Pair;2]{
        let m=(self.0+self.1)/2;
        assert!(self.0<m && m<self.1);
        [Pair(self.0,m),Pair(m,self.1)]
    }
    fn width(self)->Z {self.1-self.0}
    fn pow(self)->Pair {
        let m=self.0.abs().max(self.1.abs());
        let n=0.max(self.0).max(-self.1);
        Pair(mul(n,n),top(m,m))
    }
}
impl Add for Pair {
    type Output=Self;
    fn add(self,y:Pair)->Pair{Pair(self.0+y.0,self.1+y.1)}
}
impl Sub for Pair {
    type Output=Self;
    fn sub(self,y:Pair)->Pair{Pair(self.0-y.1,self.1-y.0)}
}
impl Mul for Pair {
    type Output=Self;
    #[inline(always)]
    fn mul(self,y:Pair)->Pair {
        if self.0>=0 && y.0>=0 {return Pair(mul(self.0,y.0),top(self.1,y.1));}
        let (l,h)=(self.0 as i128,self.1 as i128);
        let (a,b)=(y.0 as i128,y.1 as i128);
        let low=(l*a).min(l*b).min(h*a).min(h*b);
        let high=(l*a).max(l*b).max(h*a).max(h*b);
        Pair((low>>44).try_into().unwrap(),((high+MASK)>>44).try_into().unwrap())
    }
}

fn num(a:Z)->Pair {exact(a*S)}
fn rat(a:Z,b:Z)->Pair {Pair(ratio(a,b),ceil(a,b))}
fn root(x:Z)->Z {assert!(x>=0);(x as i128*S as i128).isqrt().try_into().unwrap()}
impl Pair {
    fn minabs(self)->Z {self.0.max(-self.1).max(0)}
    fn ramp(self)->Pair {Pair(self.0.max(0),self.1.max(0))}
    fn den(self,w:Pair)->Pair {
        assert!(w.0>0);
        Pair(ratio(self.0,if self.0<0{w.0}else{w.1}),
             ceil(self.1,if self.1<0{w.1}else{w.0}))
    }
}
fn var(x:Pair)->Pair {
    let y=x-exact(S/2);
    exact(S/4)-y.pow()
}
fn split<const N:usize>(box0:[Pair;N], weights:[Z;N],mut test:impl FnMut([Pair;N])->bool)->(usize,usize) {
    let mut stack=vec![(box0,0usize)];let (mut count,mut dep)=(0,0);
    while let Some((v,d))=stack.pop(){
        if test(v) {count+=1;dep=dep.max(d);continue;}
        let i=(0..N).max_by_key(|&k|weights[k]*v[k].width()).unwrap();
        assert!(d<96 && v[i].width()>1,"unresolved {:?}",v.map(|a|(a.0 as f64/S as f64,a.1 as f64/S as f64)));
        for half in v[i].split(){let mut s=v;s[i]=half;stack.push((s,d+1));}
    }
    (count,dep)
}

// The Gram bound and its two rank-one tests. Both p,q are
// unnormalized outcome weights on the full state.
#[derive(Clone,Copy)]
struct Test { c0:Z,c1:Z,c2:Z,c3:Z }
impl Test {
    // ell=y/(x+y), omega=m/n
    fn verify(self,x:Z,y:Z,m:Z,n:Z)->bool{
        x*(n*self.c0+m*self.c2)>y*(n*self.c1-m*self.c3)
    }
    fn cap(self)->bool{self.verify(157,43,0,1)}
    fn inc(self,high:bool)->bool{
        // 5(1+14 omega/5)(C0+omega C2) -15 omega(C1-omega C3).
        let a=5*self.c0;
        let b=14*self.c0+5*self.c2-15*self.c1;
        let c=14*self.c2+15*self.c3;
        let (m,n)=if high{(49i128,549i128)}else{(0,1)};
        let (u,v)=(215i128,1753i128);
        let (d,e,f)=(a as i128,b as i128,c as i128);
        if d*v*v+e*u*v+f*u*u<=0{return false}
        if m==0 {
            if e>0{return true}
        } else if d*n*n+e*m*n+f*m*m<=0{return false}
        if f<=0 || e*n+2*f*m>=0 || e*v+2*f*u<=0{return d>0 || m>0 || e>0}
        4*d*f>e*e
    }
}
fn gram(a:Pair,b:Pair,l:Pair,da:Pair,db:Pair,d:Pair,raw:Pair,disc:Pair)->Test{
    // C0, C1 can also be used by themselves in the cap test.
    let t=ONE-a;
    let p=a*l;
    let x=(a*(ONE-p)).intersect(var(a)+a.pow()*(ONE-l));
    let diff=(b-raw).intersect((b-a+rat(2,3))*rat(1,2)-(raw-(a+b-rat(2,3))*rat(1,2)));
    let v=a*(ONE-l)*(diff.pow()-da*db);
    let m=da*b.pow()*(ONE-p)*(ONE-l);
    let _=d;
    Test{c0:(t*x*db).0,c1:(t*disc).1,c2:v.0,c3:m.0}
}
fn check_bob(rect:[Pair;3])->bool{
    let [a,b,l]=rect;
    let u=a+num(3)*b-TWO;
    let v=num(3)*a+b-TWO;
    let z=TWO*a-ONE;
    let m=(z.pow()+u.pow()*rat(1,2)).intersect((TWO*b-ONE).pow()+v.pow()*rat(1,2));
    if m.0>S{return true}
    let h=ONE+rat(4,15)*m.intersect(UNIT);
    let da=h*u.pow()*rat(1,24); let db=h*v.pow()*rat(1,24);
    let base=(a+b-rat(2,3))*rat(1,2);
    let extra=h*u*v*rat(1,24);
    let raw=base+extra; let d=(raw-l*a*b)
      .intersect(rat(1,6)-l*rat(1,4)+(a+b-ONE)*(ONE-l)*rat(1,2)
                          -l*(a-rat(1,2))*(b-rat(1,2))+extra);
    let disc=(d.pow()-da*db).intersect((d-extra)*(d+extra));
    if disc.1<=0{return true}
    let p=a*l;let q=b*l;
    let x=(a*(ONE-p)).intersect(var(a)+a.pow()*(ONE-l));
    let y=(b*(ONE-q)).intersect(var(b)+b.pow()*(ONE-l));
    if 157*(x*db).0>43*disc.1 || 157*(y*da).0>43*disc.1 {return true}
    if d.0<0 {
        if 16*p.0<5*S || 16*p.1>11*S || x.0<=0{return false}
        let term=num(4)*rat(1,3)+u*(ONE-TWO*q)
             -(u*(ONE-TWO*p)*d).den(x)-h*z*v*rat(1,3);
        if term.0<=0{return false}
        let low=mul(term.0,root(var(p).0))
              +mul(v.minabs(),root((rat(2,3)*h*x).0));
        if 5*low<=14*top(-d.0,root(8*S)+1){return false}
    }
    if d.1<=0{return true}
    let inc=gram(a,b,l,da,db,d,raw,disc);
    if inc.cap() || inc.inc(false){return true}
    if 25*q.1>S || !inc.verify(157,43,3,23){return false}
    let dec=gram(b,a,l,db,da,d,raw,disc);
    if !dec.verify(17,3,0,1) || !dec.verify(157,43,13,193){return false}
    inc.inc(true) || (dec.verify(33,7,0,1) && dec.verify(157,43,4,69))
}
fn bob(){
    let r=Pair(S/4096,4095*S/4096);
    println!("Binary partitions geometry {:?}",split([r,r,UNIT],[8,8,4],check_bob));
}
// d_0(s)=s-2+1/A(s), A(s)=sum s^j/(2j+3).
fn cap_d0(x:Z)->Z {
    let mut v=0;
    for i in (0..=36).rev(){v=mul(v,x)+S/(2*i+3)}
    x-2*S+ceil(S,v)
}
fn low_b(x:Z)->Z{
    let mut v=0;
    for i in (0..=36).rev(){v=mul(v,x)+2*S/((2*i+1)*(2*i+3))}
    v
}
fn inc_base(s:Pair)->bool{
    if s.1*10<=S{return true}  // small s is analytic
    let d=exact(cap_d0(s.0).max(0));
    let a=(ONE-s).pow()-(ONE-s)*(ONE-s*rat(1,5))*d;
    let b=TWO*(ONE-s)-(rat(28,15)+rat(4,5)*s)*d;
    let c=ONE+rat(19,20)*d;
    a.0>0 && (num(4)*a*c-(exact(0)-b).ramp().pow()).0>0
}
fn curvature(rect:[Pair;2])->bool{
    let [p,q]=rect;
    let cut=ceil(43,50);
    if p.0+q.0>cut{return true}
    let s=(p+q).intersect(Pair(0,cut));
    let d=cap_d0(s.0);
    if d<=0{return true}
    let y=ONE-p;
    if y.0<=0{return false}
    let g=ceil(d,(y*(y+q*exact(d))).0);
    let h=mul(S-q.1,low_b(s.0));
    let e=(p+q*rat(1,2)).intersect(Pair(0,cut));
    if e.1>=S{return false}
    let p0=(ONE-e)*(ONE-e*rat(1,5));
    let p1=rat(6,5)-e*rat(2,5);
    let j=(p*p1).den(p0+q*p1*rat(1,2));
    let r=|t:Z|{
        let t0=(h-top(t,S-h)).max(0);
        let u=ratio(mul(t0,t0),top(S-h,top(S-q.0,S-s.0)));
        exact((g-u).max(0))
    };
    let slack=q*rat(34,15);
    if (r((4*j.1+4)/5)*(ONE+slack)).1>=S{return false}
    let cost=p0*(ONE+(p*p1).den(num(50)*p0)).pow();
    (r(j.1)*(cost+slack)).1<S
}

fn decrease(rect:[Pair;2],high:bool)->bool{
    let [x,z]=rect;
    let k=rat(43,200);
    let h=if 10*z.1<=S{
        (rat(11,10)*z).den(ONE-x.pow())
    }else if 10*z.0>=S && 25*z.1<=16*S{
        (rat(3,4)*z).den((ONE+rat(3,2)*z+rat(3,10)*z.pow())*
                         (ONE-(rat(16,25)-rat(2,5)*z)*x.pow()))
    }else if 10*z.0<S {
        // Box touches the discontinuity. Use the larger of the two bounds.
        if 25*z.1>16*S{return false}
        let a=rat(11,100).den(ONE-x.pow());
        let b=(rat(3,4)*z).den((ONE+rat(3,2)*z+rat(3,10)*z.pow())*
                         (ONE-(rat(16,25)-rat(2,5)*z)*x.pow()));
        Pair(0,a.1.max(b.1))
    }else{k};
    let u=(num(25)*z-ONE).ramp()*rat(1,24);
    let e=(x.pow()+u.pow()*rat(1,2)).intersect(Pair(0,ceil(9,10)));
    let w=u.pow().den(num(3)*(ONE-e)*(ONE-e*rat(1,5)));
    let c=if high{rat(7,40)+rat(13,20)*w}else{rat(3,20)+rat(9,10)*w};
    let inc=((ONE+x.pow()*rat(1,5))*z.pow()).den(
        (ONE-x.pow())*(ONE+(num(45)+num(31)*x.pow()+num(21)*z.pow())*z.pow()*rat(1,25)));
    c.0>h.1.max(inc.1).min(k.1)
}
fn curves(){
    let range=Pair(0,ceil(43,50));
    println!("Increasing, initial {:?}",split([range],[1],|[s]|inc_base(s)));
    println!("Increasing, tangent {:?}",split([range,range],[1,1],curvature));
    for b in [false,true] {
        let edge=Pair(0,if b {ceil(3,5)} else {S/2});
        println!("Decreasing high={} {:?}",b,split([edge,UNIT],[1,3],|r|decrease(r,b)));
    }
}
fn main(){curves();bob();}
