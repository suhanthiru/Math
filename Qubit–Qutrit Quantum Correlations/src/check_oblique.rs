//! Exhaustive interval check for the qubit chord in the oblique theorem.
//! Rust >= 1.86, standard IEEE binary64, no fast math.  Every elementary
//! operation on bounds is rounded out (or exact, e.g. dyadic coordinates).
use std::ops::{Add,Sub,Mul,Div};
use std::time::Instant;
#[derive(Clone,Copy,Debug)]
struct I { l:f64, h:f64 }
#[inline(always)]
fn pt(x:f64)->I { I{l:x,h:x} }
#[inline(always)]
fn dn(x:f64)->f64 { x.next_down() }
#[inline(always)]
fn up(x:f64)->f64 { x.next_up() }
#[inline(always)]
fn box2(l:f64,h:f64)->I { I{l,h} }
impl Add for I {
    type Output=I;
    #[inline(always)]
    fn add(self,r:I)->I {box2(dn(self.l+r.l),up(self.h+r.h))}
}
impl Sub for I {
    type Output=I;
    #[inline(always)]
    fn sub(self,r:I)->I {box2(dn(self.l-r.h),up(self.h-r.l))}
}
impl Mul for I {
    type Output=I;
    #[inline(always)]
    fn mul(self,r:I)->I {
        let a=self.l*r.l; let b=self.l*r.h; let c=self.h*r.l; let d=self.h*r.h;
        box2(dn(a.min(b).min(c.min(d))),up(a.max(b).max(c.max(d))))
    }
}
impl Div for I {
    type Output=I;
    #[inline(always)]
    fn div(self,r:I)->I {
        assert!(r.l>0.);
        self*box2(dn(1./r.h),up(1./r.l))
    }
}
impl I {
    #[inline(always)]
    fn sq(self)->I {
        let x=self.l*self.l; let y=self.h*self.h;
        box2(if self.l<=0. && self.h>=0.{0.}else{dn(x.min(y)).max(0.)},up(x.max(y)))
    }
    #[inline(always)]
    fn cut(self,a:f64,b:f64)->I { box2(self.l.max(a),self.h.min(b)) }
    #[inline(always)]
    fn both(self,r:I)->I { box2(self.l.max(r.l),self.h.min(r.h)) }
}
const ONE:I=I{l:1.,h:1.};
const TWO:I=I{l:2.,h:2.};
const N:usize=512; // mesh for the two scalar arguments
const Z:usize=128; // mesh in squared Bloch radius
const B:usize=10; // number of odd tests
fn curvature(s:f64)->f64 {
    if s<0.5 {return up(11./60.)}
    // c(s) decreases after 1/2. Drop its negative series tail.
    let mut a=0.;
    let mut d=1./2f64.powi(96);
    for k in (0..96).rev() {
        let v=up(d-dn(1./((2*k+3) as f64)));
        a=up(v+up(s*a));
        d*=2.;
    }
    a
}
struct Lookup { low:Vec<f64>, c:Vec<f64>, k:Vec<f64>, tests:[[I;6];B] }
fn setup()->Lookup {
    let mut low=vec![0f64;N*(2*N+1)];
    let mut c=vec![0.;N]; let mut k=vec![0.;N];
    let mut cc=[0.;Z];
    for i in 0..Z {cc[i]=curvature(i as f64/Z as f64);}
    for i in 0..N {
        let s=i as f64/N as f64;
        c[i]=curvature(s); k[i]=dn(4./((2.-s)*(1.-s)));
        let row=&mut low[i*(2*N+1)..(i+1)*(2*N+1)];
        row.fill(-1e10);
        for j in (i*Z/N)..Z {
            let l=(j as f64/Z as f64).max(s);
            let h=(j+1) as f64/Z as f64;
            let p=dn((1.-h+s)/(2.-h));
            let m=dn(4./((2.-l)*(1.-l)));
            for v in 0..=2*N {
                let y=(v as f64/N as f64)-1.;
                let a=dn(p-y).max(0.);
                row[v]=row[v].max(up(cc[j]-dn(m*dn(a*a))));
            }
        }
    }
    let mut tests=[[ONE;6];B];
    for (j,row) in tests.iter_mut().enumerate() {
        let x=pt(j as f64)/pt(B as f64);
        let y=pt((j+1) as f64)/pt(B as f64);
        let mut a=x; let mut b=y;
        for k in 0..5 {
            a=a*x.sq(); b=b*y.sq();
            row[k]=pt(3.)*(b-a)/pt((2*k+3) as f64);
        }
        row[5]=row[1]/row[0];
    }
    Lookup{low,c,k,tests}
}
impl Lookup {
    // Returns an upper bound for the normalized negative Hessian.
    // j=B/(A+B) ranges in [-1,1]. The first lookup bounds the case
    // u>j, the separate estimate bounds the case j>u.
    #[inline(always)]
    fn hess(&self,s:I,j:I)->f64 {
        let i=((s.l*(N as f64)) as usize).min(N-1);
        let v=((up(j.h+1.)*(N as f64)) as usize+1).min(2*N);
        let c=self.low[i*(2*N+1)+v];
        let r=dn(j.l-up(1./dn(2.-s.h)));
        if r>0. { c.min(up(self.c[i]-dn(self.k[i]*dn(r*r)))) } else { c }
    }
}

// Comparison with the envelope of a sum of reciprocals. We choose a point
// by floating arithmetic. Only the final directed tangent is used.
fn angle(rows:&[[f64;3];B],n:f64,f:f64,cap:f64)->bool {
    if n<0. {return true}
    if !cap.is_finite() || cap<=0. {return false}
    let slope=|t:f64| ->f64 {
        let mut v=f;
        for &[m,d,g] in rows {
            v-=m*g/((d+g*t)*(d+g*t));
        }
        v
    };
    let mut t=0.;
    if slope(0.)<0. {
        if slope(cap)<=0. {t=cap}
        else {
            let (mut a,mut b)=(0.,cap);
            for _ in 0..18 {
                let m=(a+b)*0.5;
                if slope(m)<0. { a=m }else{ b=m }
            }
            t=0.5*(a+b);
        }
    }
    let mut z=dn(-n);
    let mut l=f;
    for &[m,d,g] in rows {
        if m<=0. {continue}
        let v=up(d+up(g*t));
        let a=dn(d+dn(g*t));
        if a<=0. {return false}
        let y=dn(m/v); let h=up(up(m/a)/a);
        z=dn(z+dn(2.*y-up(h*d)));
        l=dn(l-up(h*g));
    }
    dn(z+dn(cap*l.min(0.)))>0.
}

#[derive(Debug,Clone,Copy)]
struct Cell { mode:u8, b:[I;4], depth:u32 }
impl Cell {
    // coordinates (X^2,t,a or b,p), with L=t*a, R=t*b.
    fn proves(&self,data:&Lookup)->bool {
        let [s,t,h,p]=self.b;
        let q=ONE-p;
        let (a,b)=if self.mode==0 {(ONE,h)}else{(h,ONE)};
        if (b*t).l>1. {return true}
        let l=(a*t).cut(0.,2.); let r0=(b*t).cut(0.,1.);
        let cen=ONE-q*l;
        if cen.h<0. {return true}
        let r=(ONE-r0).cut(0.,1.);
        let m=(a+b*(ONE-l)).both(b+a*r).cut(0.5,2.);
        let m2=m.sq();
        let mut j=b/m;
        if self.mode==0 {
            // b/(1+b(1-t)) is increasing in b and t
            let u=pt(h.l)/(ONE+pt(h.l)*(ONE-pt(t.l)));
            let den=ONE+pt(h.h)*(ONE-pt(t.h));
            j.l=j.l.max(u.l);
            if den.l>0. {j.h=j.h.min((pt(h.h)/den).h);}
        }
        let x2=s*(ONE-l).sq();
        let dif=s*a*(TWO-l);
        let u=ONE-s;
        let v=ONE-x2;
        let g1=ONE-s*(ONE-pt(0.5)*l);
        let g2=ONE-s*(ONE-pt(0.5)*l)*(ONE-l);
        let p2=pt(0.25)*s*l.sq();
        let pk=pt(0.5)*s*l*(p-q*(ONE-l));
        let d12=(p2+g1*g2-pk*(g1+g2)).h.max(0.);
        let mut rows=[[0.,1.,0.];B];
        if a.l>0. {
            for (out,&[e,f,g,h0,i,c]) in rows.iter_mut().zip(&data.tests) {
                // Integrate the squared weight at both lower endpoints.
                let sm=pt(s.l)+pt(x2.l.max(0.));
                let prod=pt(s.l)*pt(x2.l.max(0.));
                let norm=e-TWO*f*sm+g*(sm.sq()+TWO*prod)-TWO*h0*sm*prod+i*prod.sq();
                assert!(norm.h>0.);
                let aa=ONE-c*x2;
                let bb=ONE-c*s;
                let k=dif*((ONE-c).sq()-c.sq()*u*v);
                let w=b*(TWO-r0);
                let nu=(u*aa.sq()*w+k).both(v*bb.sq()*w+r.sq()*k);
                let num=nu.sq().l;
                if num<=0. {continue}
                let dr=(c*dif-b*aa).both(r*c*dif-b*bb);
                let sub=s*a*(ONE-pt(0.5)*l);
                let d=(g1*dr-sub*bb).both(g2*dr-sub*aa*r);
                let den=(d.sq()+p2*dr.sq()-TWO*pk*d*dr).h;
                let factor=(pt(9.)/pt(20.))*a.sq()*e.sq()/norm;
                let val=dn(factor.l*num);
                if val>0. {
                    *out=[val,den.max(1e-20),up(d12*up(aa.h*bb.h)).max(0.)];
                }
            }
        }
        // Angle penalty >= [T(mean^2)-1]/X^2.
        let cc=cen.l.max(0.);
        let q0=dn(cc*cc).max(0.);
        let w0=dn(s.l*q0).max(0.);
        let mut v0=0.;
        for k in (1..=8).rev(){v0=dn(dn(1./((2*k+1) as f64))+dn(w0*v0));}
        let penalty=dn(q0*v0).max(0.);
        let cap=if t.l>0. {up((4.*r.h)/dn(t.l*t.l))}else{f64::INFINITY};
        let ok=|n:f64|->bool {
            if n<0. {return true}
            let c=if penalty>0. {cap.min(up(n/penalty))}else{cap};
            angle(&rows,n,penalty,c)
        };
        if ok(up(up(11./60.)*m2.h)) {return true}
        // Integrate from each endpoint of the chord. On both segments
        // the normalized density after the change of variable is 2v.
        let iter=|cnt:usize|->f64 {
            let mut left=0.;
            let mut right=0.;
            for k in 0..cnt {
                // dyadic bins
                let w=box2(k as f64/cnt as f64,(k+1) as f64/cnt as f64);
                let e=(2*k+1) as f64/((cnt*cnt) as f64);
                let at=|xi:I|->f64 {
                    let s0=(s*xi.sq()).cut(0.,1.);
                    let j0=(j*xi).cut(-1.,1.);
                    data.hess(s0,j0)
                };
                left=up(left+up(e*at(ONE-l*(ONE-p*w))));
                right=up(right+up(e*at(ONE-l*q*w)));
            }
            (m2*(pt(right)+p*(pt(left)-pt(right)))).h
        };
        if ok(iter(4)) {return true}
        if self.depth<15 {return false}
        if ok(iter(16)) {return true}
        if self.depth<25 {return false}
        if ok(iter(64)) {return true}
        if self.depth<40 {return false}
        if ok(iter(256)) {return true}
        if self.depth>=66 {
            eprintln!("uncovered {:?} n={} f={} c={} rows={:?}",self,iter(512),penalty,cap,rows);
            panic!("could not finish");
        }
        false
    }
    fn split(self)->[Self;2] {
        let mut k=0;
        let mut width=0.;
        let mult=[1.0,1.0,0.85,0.45];
        for (i,t) in self.b.iter().enumerate() {
            let u=(t.h-t.l)*mult[i];
            if u>width { width=u; k=i; }
        }
        let mut lo=self; lo.depth+=1;
        let mut hi=lo;
        let r=self.b[k];
        let mid=0.5*(r.l+r.h);
        assert!(mid>r.l && mid<r.h);
        lo.b[k].h=mid;
        hi.b[k].l=mid;
        [lo,hi]
    }
}

fn main(){
    let clock=Instant::now();
    let table=setup();
    println!("setup {:?}",clock.elapsed());
    for mode in 0..=1 {
        let unit=box2(0.,1.);
        let mut stack=vec![Cell{mode,depth:0,b:[unit,box2(0.,if mode==0{2.}else{1.}),
                         unit,box2(5./16.,11./16.)]}];
        let mut leaves=0usize;
        let mut depth=0;
        while let Some(c)=stack.pop() {
            if c.proves(&table){
                leaves+=1;
                depth=depth.max(c.depth);
                if leaves%500000==0 { println!("case {} leaves {} {:?} {:?}",mode,leaves,clock.elapsed(),c.b); }
            }else{stack.extend(c.split());}
        }
        println!("case {} leaves {} maximum depth {} elapsed {:?}",mode,leaves,depth,clock.elapsed());
    }
    println!("OBLIQUE INTERVALS VERIFIED");
}
