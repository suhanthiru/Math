//! Alternative, integer-only verifier for both oblique estimates.
//! Compile with -C overflow-checks=yes. The scale is 2^36. Axes and
//! integration grids are regenerated, no partition or result is read.
use std::ops::{Add,Sub,Mul};
type Z=i64;
const S:Z=1<<36;
const MASK: i128=(S-1) as i128;
#[inline(always)]
fn mul(a:Z,b:Z)->Z {((a as i128*b as i128)>>36).try_into().unwrap()}
#[inline(always)]
fn top(a:Z,b:Z)->Z {((a as i128*b as i128+MASK)>>36).try_into().unwrap()}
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
        Pair((low>>36).try_into().unwrap(),((high+MASK)>>36).try_into().unwrap())
    }
}
fn geometric(s:Z,n:Z)->Z {
    let mut r=0;
    for i in (1..=n).rev() {r=mul(r,s)+S/(2*i+1);}
    r
}
// Direct cover of d,r,H. For |d|>=3/8 minimize the quadratic analytically.
fn bob(far:bool) {
    let mut stack=vec![([if far {Pair(3*S/8,S)}else{Pair(0,3*S/8)},
                          Pair(-S,S),Pair(-ceil(14,5),ceil(14,5))],0)];
    let mut count=0usize; let mut depth=0;
    while let Some((x,k))=stack.pop() {
        let [d,r,h]=x;
        let t=ONE-d.pow();
        let a=Pair(((t.0 as i128*S as i128)/8).isqrt() as Z,
                   ((t.1 as i128*S as i128)/8).isqrt() as Z+1);
        let l=a-d*r;
        let m=ONE-r.pow();
        let n=m*(m+l.pow());
        let coef=geometric(S-top(t.1,m.1),14);
        let succeeds=if far {
            let left=mul(coef,(d-a*r).pow().0);
            200*left>43*(l.pow().1+top(coef,(n*d.pow()).1))
        }else{
            let absr=r.0.max(-r.1).max(0);
            let w=(ceil(14,5)-h.0.max(-h.1).max(0)).max(0);
            let slack=mul(coef,(r-d*h).pow().0);
            let target=top(w,w);
            (5*absr>14*d.1 && 275*mul(coef,mul(absr,absr))>196*S)
            || 11*slack>target
            || 11*(m-l*h).pow().0>top(n.1,target-11*slack)
        };
        if succeeds {count+=1;depth=depth.max(k);continue}
        assert!(k<85,"uncovered Bob cell {:?}",x);
        let widths=[4*d.width(),r.width(),if far{0}else{h.width()/3}];
        let i=(0..3).max_by_key(|&j|widths[j]).unwrap();
        for half in x[i].split(){let mut y=x;y[i]=half;stack.push((y,k+1));}
    }
    println!("Bob far={} leaves={} depth={}",far,count,depth);
}

const NX:usize=512;
const NY:usize=384;
const NS:usize=128;
// Upper bounds on the two terms in c(s) - 4(u-j)^2 / ((2-s)(1-s)).
// Table argument x is the lower endpoint of the longitudinal square.
struct Curv {val:Vec<Z>, right:Vec<(Z,Z)>}
fn curv()->Curv {
    let mut right=vec![];
    let mut val=vec![0;(2*NY+1)*NX];
    for i in 0..NX {
        let x=S*i as Z/NX as Z;
        let c=|s:Z| if s<S/2{ceil(11,60)}else{
            // Use T(s)>=1+s*geometric(s,128).
            ceil(S,2*S-s)-geometric(s,128)
        };
        let q=|s:Z| ratio(4*S,top(2*S-s,S-s));
        right.push((c(x),q(x)));
        let coeff:Vec<_>=((i*NS/NX)..NS).map(|k|{
            let l=(S*k as Z/NS as Z).max(x);
            let h=S*(k+1) as Z/NS as Z;
            (c(l),q(l),ratio(S-h+x,2*S-h))
        }).collect();
        for j in 0..=2*NY {
            let y=ceil(j as Z,NY as Z)-S;
            let mut best=-1000*S;
            for &(cc,dd,mm) in &coeff {
                let r=(mm-y).max(0);
                best=best.max(cc-mul(dd,mul(r,r)));
            }
            val[i*(2*NY+1)+j]=best;
        }
    }
    Curv{val,right}
}
impl Curv {
    #[inline(always)]
    fn bound(&self,r:Pair,y:Pair)->Z {
        let ix=(r.0/(S/NX as Z)).clamp(0,NX as Z-1) as usize;
        let iy=(((y.1+S)*NY as Z+S-1)/S).clamp(0,2*NY as Z) as usize;
        let l=self.val[ix*(2*NY+1)+iy];
        let (c,q)=self.right[ix];
        let t=y.0-ceil(S,2*S-r.1.min(S));
        if t>0 {l.min(c-mul(q,mul(t,t)))}else{l}
    }
}
// Dyadic endpoints, smaller intervals near 1. Store mass and intervals
// for E(1-s^2)^i under the conditional measure 3s^2 ds on each bin.
const BINS:[Z;11]=[0,7,12,16,19,22,25,27,29,31,32];
const NB:usize=BINS.len()-1;
struct Bin { mass:Z,ls:[Pair;5] }
fn make_bin(j:usize,equal:bool)->Bin {
    let (a,b,scale)=if equal {(j as i128,j as i128+1,10i128)}
            else {(BINS[j] as i128,BINS[j+1] as i128,32i128)};
    let m=b.pow(3)-a.pow(3);
    let mut t=[ONE;5];
    for i in 1..5 {
        let k=2*i as u32+3;
        let n=3*(b.pow(k)-a.pow(k))*S as i128;
        let d=k as i128*m*scale.pow(k-3);
        t[i]=Pair((n/d) as Z,((n+d-1)/d) as Z);
    }
    let ls=[ONE,ONE-t[1],ONE-TWO*t[1]+t[2],
            ONE-exact(3*S)*(t[1]-t[2])-t[3],
            ONE-exact(4*S)*(t[1]+t[3])+exact(6*S)*t[2]+t[4]];
    Bin{mass:(m*S as i128/scale.pow(3)) as Z,ls}
}
impl Bin {
    fn weight(&self,x:Z,y:Z)->Z {
        let [_,v,w,u,z]=self.ls;
        let a=exact(x); let b=exact(y);
        let p=(ONE-a)*(ONE-b); let q=a*(ONE-b)+b*(ONE-a); let r=a*b;
        let den=p.pow()+TWO*p*q*v+(q.pow()+TWO*p*r)*w+TWO*q*r*u+r.pow()*z;
        ratio(self.mass,den.1)
    }
}

// Angle variable is nonnegative. Each test is B/(C+D*angle). Prove a
// lower bound by slicing this one-dimensional interval, without tangents.
struct Sum {terms:[(Z,Z,Z);NB], slope:Z, cap:Z}
impl Sum {
    fn above(&self,v:Z)->bool {
        if v<0 {return true}
        let mut y=0;
        let mut n=0;
        while n<24 {
            let gap=v-mul(self.slope,y);
            if gap<0 {return true}
            let limit=if self.slope==0 {self.cap} else {
                self.cap.min((S as i128*(v+2) as i128/self.slope as i128+1).min(8192*S as i128) as Z)
            };
            let mut z=(y+S/12).max(y*2).min(limit);
            for _ in 0..6 {
                let mut a=0;
                for &(num,d,e) in &self.terms {
                    if num==0 {continue}
                    let den=d+top(e,z);
                    a+=ratio(num,den);
                    if a>gap {break}
                }
                if a>gap {break}
                z=(z+y)/2;
                if z<=y {return false}
            }
            // Recheck the entire closed subinterval. This also handles
            // the case of six unsuccessful trial steps above.
            let mut a=0;
            for &(num,d,e) in &self.terms {
                if num==0 {continue}
                a+=ratio(num,d+top(e,z));
                if a>gap {break}
            }
            if a<=gap {return false}
            if z>=self.cap && self.cap<8192*S {return true}
            if mul(z,self.slope)>v {return true}
            if z<=y {return false}
            y=z;n+=1;
        }
        false
    }
}
fn cell(x:[Pair;4],mode:u8,lev:u32,g:&Curv,w:&[Bin;NB])->bool {
    let [h,s,p,t]=x;
    let (a,b)=if mode==0 {(ONE,h)}else{(h,ONE)};
    let q=ONE-p;
    if (b*t).0>S {return true}
    let z=(b*t).intersect(UNIT);
    let l=a*t; let r=ONE-z;
    let mean=ONE-q*l;
    if mean.1<=0 {return true}
    let m=(a*r+b).intersect(a+(ONE-l)*b).intersect(Pair(S/2,2*S));
    let j=Pair(ratio(b.0,m.1),ceil(b.1,m.0));
    let tsq=t.pow().0;
    let cap=if tsq< S/1024 {8192*S} else {ceil(4*r.1,tsq).min(8192*S)};
    let cen=mean.pow().0;
    let slope=mul(cen,geometric(mul(s.0,cen),11));
    let mut sum=Sum{terms:[(0,1,0);NB],slope,cap};
    if a.0>0 {
        let y=s*(ONE-l).pow();
        let half=exact(S/2);
        let v=s*a*(TWO-l);
        let mid=ONE-l*half;
        let p2=s*(l*half).pow();
        let pk=s*(l*half)*(p-q*(ONE-l));
        let g1=ONE-s*mid;
        let g2=ONE-s*mid*(ONE-l);
        let cross=g1*g2+p2-pk*(g1+g2);
        for (i,bin) in w.iter().enumerate() {
            let f=ONE-bin.ls[1];
            let u=ONE-y*f; let v0=ONE-s*f;
            // Use the factored divided difference with both arguments.
            let diff=v*((ONE-f).pow()-(ONE-s)*(ONE-y)*f.pow());
            let term=(TWO-z)*b;
            let disc=((ONE-s)*term*u.pow()+diff).intersect((ONE-y)*term*v0.pow()+diff*r.pow());
            if disc.pow().0==0 {continue}
            let df=(v*f-u*b).intersect(r*v*f-v0*b);
            let v1=s*mid*a;
            let e=(g2*df-v1*r*u).intersect(g1*df-v1*v0);
            let den1=e.pow()+p2*df.pow()-TWO*pk*df*e;
            let den2=(e-pk*df).pow()+(p2-pk.pow())*df.pow();
            let den=den1.intersect(den2);
            let num=mul(mul(a.pow().0,disc.pow().0),bin.weight(s.0,y.0));
            sum.terms[i]=(num*9/20,den.1.max(64),(cross*u*v0).1.max(0));
        }
    }
    if sum.above(top(m.pow().1,ceil(11,60))) {return true}
    // For v in [0,1] the two affine abscissas are p*v and 1-(1-p)*v.
    let test=|n:Z|->bool {
        let mut left=0;
        let mut right=0;
        let eval=|arg:Pair|->Z{g.bound(s*arg.pow(),j*arg)};
        for i in 0..n {
            let at=Pair(i*S/n,((i+1)*S+n-1)/n);
            let w1=ONE-l*(ONE-p*at);
            let w2=ONE-l*q*at;
            left+=(2*i+1)*eval(w1);
            right+=(2*i+1)*eval(w2);
        }
        let at=if left>right {p.1}else{p.0};
        let total=right+top(left-right,at);
        let bound= -(-total).div_euclid(n*n);
        sum.above((exact(bound)*m.pow()).1)
    };
    if test(5) {return true}
    if lev>11 && test(19) {return true}
    if lev>21 && test(58) {return true}
    if lev>34 && test(172) {return true}
    assert!(lev<67,"failed {:?}, penalty {} terms {:?}",x,slope,sum.terms);
    false
}
fn main(){
    bob(true);bob(false);
    let g=curv();
    let equal=std::env::args().any(|x|x=="--equal");
    println!("equal bins={}",equal);
    let w:[Bin;NB]=std::array::from_fn(|i|make_bin(i,equal));
    for mode in 0..=1 {
        let start=[UNIT,UNIT,Pair(5*S/16,11*S/16),Pair(0,if mode==0{2*S}else{S})];
        let mut stack=vec![(start,0)];
        let mut leaves=0; let mut depth=0;
        while let Some((b,k))=stack.pop() {
            if cell(b,mode,k,&g,&w){
                leaves+=1;
                depth=depth.max(k);
                if leaves%500000==0 {println!("{} {} {:?}",mode,leaves,b);}
            }else{
                let mult=[7,11,4,9];
                let i=(0..4).max_by_key(|&j|b[j].width()*mult[j]).unwrap();
                for a in b[i].split().into_iter().rev(){
                    let mut e=b;
                    e[i]=a;
                    stack.push((e,k+1));
                }
            }
        }
        println!("chord case={} leaves={} max depth={}",mode,leaves,depth);
    }
    println!("INDEPENDENT OBLIQUE CHECK PASSED");
}
