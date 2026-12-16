//! Independent verifier for the two one-sided qubit bounds and the real
//! 2 by 2 comparison on Bob. No dependencies or certificate inputs.
//! rustc --edition 2021 -C overflow-checks=yes -O src/rare_verify.rs -o tmp/rare_verify
//! All interval endpoints below are integers in units of 2^-40.
use std::cmp::{max, min};
type Z = i128;
const S: Z = 1 << 40;
const CAP: Z = (43*S+199)/200;
const EDGE: Z = (43*S+49)/50;
const AEND: Z = (256*S+624)/625;

fn dn(a:Z,b:Z)->Z { (a*b)>>40 }
fn up(a:Z,b:Z)->Z { -dn(-a,b) }
fn div(a:Z,b:Z)->Z { assert!(b>0); (a*S).div_euclid(b) }
fn ceil(a:Z,b:Z)->Z { -div(-a,b) }
fn sq(a:Z,b:Z)->Z {assert!(a<=b); if a<=0 && b>=0 {0} else {min(dn(a,a),dn(b,b))}}
fn big(a:Z,b:Z)->Z {max(up(a,a),up(b,b))}
fn prod_l(a:Z,b:Z,c:Z,d:Z)->Z {min(min(dn(a,c),dn(a,d)),min(dn(b,c),dn(b,d)))}
fn prod_h(a:Z,b:Z,c:Z,d:Z)->Z {-prod_l(-b,-a,c,d)}

// A lower bound on the divided difference with increment p, base q.
fn quotient(p:Z,q:Z)->Z {
    let mut v=S/3;
    let (mut summand,mut qpow)=(S,S);
    for i in 2..=15 {
        qpow=dn(qpow,q);
        summand=dn(summand,p+q)+qpow;
        v+=summand/(2*i+1);
    }
    v
}

#[derive(Clone,Copy)]
struct Bob {a:Z,hi:Z,b:Z,end:Z,l:Z,u:Z,v:Z,d:Z,big_d:Z}
fn bob(a:Z,hi:Z,b:Z,end:Z)->Option<Bob>{
    // Interval in a,b. The alternative expression for D uses a/3.
    let (m,n)=(a+3*b-2*S,hi+3*end-2*S);
    let (p,q)=(3*a+b-2*S,3*hi+end-2*S);
    let l=sq(m,n)/24; let u=(big(m,n)+23)/24;
    let v=sq(p,q)/24;
    if l*3>up(hi,S-a) || v*3>up(end,S-b) {return None}
    let d=max(0,(8*a+prod_l(4*S+p,4*S+q,m,n)).div_euclid(24));
    let big_d=(8*hi+prod_h(4*S+p,4*S+q,m,n)+23).div_euclid(24);
    if big_d<=0 || dn(157*a+43*l,v)>43*up(big_d,big_d){return None}
    Some(Bob{a,hi,b,end,l,u,v,d,big_d})
}

fn compare(r:Bob,s:Z,t:Z,cap:Z,k:Z,ratio:Option<Z>)->bool {
    // Real covariance of P_q,P_r after subtracting the rank-one
    // correction from a penalty on q'. Use the unexpanded determinant.
    // w = k * z^2, with z^2 in [s,t].
    let Bob{a,hi,b,end,l,u,v,d,big_d}=r;
    let bare=dn(S-cap,a)+dn(cap,l);
    // A=(1-a)/k+(1-a-lambda)*z^2 > 0. The update coefficient is z^2/A.
    let denom=div(S-hi,k)+dn(max(0,S-hi-u),s);
    if denom<=0 {return false}
    let denom_max=ceil(S-a,k)+up(S-a-l,t);
    let (jl,jh)=(div(s,denom_max),ceil(t,denom));
    let diff=b-big_d;
    let diffmax=end-d;
    let p=dn(jl,l); let q=up(jh,u);
    let cross=big(d-prod_h(p,q,diff,diffmax),big_d-prod_l(p,q,diff,diffmax));
    let e=sq(diff,diffmax);
    let scale=bare+dn(cap,dn(jl,dn(l,l)));
    if dn(scale,v+dn(jl,e))>up(cap,cross){return true}
    if let Some(m)=ratio {
        // Consider instead an upper bound m*z^2 with no truncation.
        if up(m,t)<=CAP {
            let lhs=div(v,t)+div(e,denom_max);
            // lower bound before the nonnegative jl*l^2 term, even
            // when the current lower endpoint of z^2 equals zero.
            if dn(bare,lhs)>up(m,cross){return true}
        }
    }
    false
}

fn certify_bob(mode:u8)->usize{
    // Variables are a,b, the square of x, and z. Large values of
    // either bias are handled by monotonicity of the lower penalty.
    let low=S/256;
    let mut initial=[low,S-low,low,S-low,0,AEND,0,(S+9)/10];
    if mode==1 {initial[6]=S/10; initial[7]=(16*S+24)/25;}
    if mode==2 {initial[5]=0;initial[6]=16*S/25;initial[7]=(16*S+24)/25;}
    let mut todo=vec![(initial,0)];
    let mut n=0;let mut depth=0;
    while let Some((rect,step))=todo.pop(){
        depth=max(depth,step); n+=1;
        let [a,b,c,d,x,y,z,w]=rect;
        let Some(q)=bob(a,b,c,d) else {continue};
        let Some(r)=bob(c,d,a,b) else {continue};
        let (ll,hh)=(dn(z,z),up(w,w));
        let l=match mode {
            0=>ceil(11*w,10*(S-y)),
            1=>{
                let first=10*S+15*w+3*dn(w,w);
                let second=25*S-up(16*S-10*z,y);
                ceil(375*w,2*dn(first,second))
            },
            _=>CAP,
        };
        if compare(q,ll,hh,min(l,CAP),quotient(ll,x),None){continue}
        if mode!=2 {
            let factor=25*S+dn(x,45*S+31*ll+21*x);
            let m=ceil(5*(5*S+hh),dn(S-hh,factor));
            // q and r are exchanged. For the ordinary cap test use
            // monotonicity in x^2 of its upper rational bound.
            let t=25*S+dn(y,45*S+31*ll+21*y);
            let mc=min(CAP,ceil(up(5*(5*S+hh),y),dn(S-hh,t)));
            if compare(r,x,y,mc,quotient(x,ll),None) {continue}
            if compare(r,x,y,min(CAP,up(m,y)),quotient(x,ll),Some(m)) {continue}
        }
        n-=1;
        assert!(step<58,"Bob failed {:?}",rect);
        let spans=[10*(b-a),10*(d-c),4*(y-x),6*(w-z)];
        let i=2*(0..4).max_by_key(|&j|spans[j]).unwrap();
        let mid=(rect[i]+rect[i+1])/2;
        assert!(mid>rect[i] && mid<rect[i+1]);
        let mut ra=rect; let mut rb=rect; ra[i+1]=mid; rb[i]=mid;
        todo.extend([(ra,step+1),(rb,step+1)]);
    }
    println!("Independent Bob case {}. {} leaves. Depth {}.",mode,n,depth);
    n
}

// Independent scalar bounds. Use (T(s)-1)/s directly, without cancellation.
fn moment(s:Z)->Z {
    let mut poly=0;
    for i in (1..=85).rev() {poly=S/(2*i+1)+dn(s,poly)}
    poly
}

fn d(s:Z)->Z {s-2*S+ceil(S,moment(s))}

fn constants() {
    assert!(d(43*S/50)<0);
    // Z(s) = 1-(1-s)*moment(s)
    assert!(dn(S-EDGE,moment(EDGE))>ceil(3,25));
    assert!(25*(43*S/50-AEND)>22*(EDGE-dn(EDGE,256*S/625)));
    let steps=3500;
    for i in 0..steps {
        let lo=i*S/steps;
        let hi=((i+1)*S+steps-1)/steps;
        if lo<=EDGE {
            let t=43*(S-hi)/200;
            assert!(dn(4*t,S)>=up(d(lo),up(S-t,S-t)));
        }
        if lo<=AEND {
            let c=ceil(3*hi,5*(99*S/100-hi));
            let a=ceil(S+c,9801*S/10000);
            assert!(up(up(a,a),up(EDGE,up(S+(hi+4)/5,S-lo)))<121*S/100);
        }
    }
    // Rectangular mesh and a different test for the derivative of M.
    let steps=1400;
    let mut n=0;
    for i in 0..steps {
        let a=i*S/steps;
        let b=((i+1)*S+steps-1)/steps;
        if a>EDGE{break}
        let mut av=0;
        for j in 0..=steps {
            let u=j*S/steps;
            let v=((j+1)*S+steps-1)/steps;
            if u>AEND || a+u>EDGE {break}
            let t=25*S+up(45*S+31*b+21*v,v);
            if dn(1000*(5*S+a),u)>43*up(S-a,t) {continue}
            // lower Z(a+u) from 64 nonnegative terms
            let mut z=0;
            for k in (0..64).rev(){
                z=dn(z,a+u)+2*S/((2*k+1)*(2*k+3));
            }
            z=dn(S-v,z);
            let dp=ceil(6*S,dn(S-b,5*S+b));
            let lhs=dn(z,25*S-21*up(v,v));
            let rhs=up(up(b,S-z),up(t,dp)-31*u);
            assert!(lhs>rhs,"derivative {} {}",i,j);
            av+=1;
        }
        n+=av;
    }
    println!("Independent scalar checks passed. {} derivative tests.",n);
}

const TERMS:Z=67;
fn w_lo(p:Z,q:Z)->Z{
    // Expand into homogeneous terms instead of dividing two T values.
    let (mut v,mut sum)=(0,0);
    for i in (1..=TERMS).rev(){
        v=S/(2*i+1)+dn(v,q);
        sum=v+dn(sum,p+q);
    }
    sum
}
fn w_hi(p:Z,q:Z)->Z {
    let s=p+q;
    assert!(s<=EDGE);
    let (mut v,mut sum)=(0,0);
    let mut pow=S;
    for i in (1..=TERMS).rev(){
        v=(S+2*i)/(2*i+1)+up(v,q);
        sum=v+up(sum,s);
        pow=up(pow,s);
    }
    sum+ceil(pow,2*(S-s))
}

fn root(p:Z,r:Z,bound:Z,lower:bool)->Z{
    // Bisection in Y, not Y^2. If we exceed the scalar edge
    // in the lower search that comparison is simply inconclusive.
    let (mut lo,mut hi)=(0,S);
    for _ in 0..11 {
        let m=(lo+hi)/2;
        if lower {
            let q=up(m,m);
            if p+q<=EDGE && up(up(m,r),w_hi(p,q))<bound {lo=m}
            else {hi=m}
        } else {
            let q=dn(m,m);
            if p+q>EDGE || dn(dn(m,r),w_lo(p,q))>bound {hi=m}
            else {lo=m}
        }
    }
    if lower {lo} else {hi}
}

fn curve(a:Z,b:Z,z:Z,w:Z)->bool {
    let e=10*S+15*z+3*up(z,z);
    let f=25*S-dn(16*S-10*z,a);
    let goal=div(375*z,2*up(e,f));
    if goal>=CAP {return true}
    let v=dn(z,w_lo(a,dn(z,z)));
    let y=up(w,w_hi(b,up(w,w)));
    const GRID:Z=224;
    let mut integral=0;
    let mut slope=0;
    for k in 1..=GRID {
        let i=GRID-k;
        let r=i*i*S/(GRID*GRID);
        let h=((i+1)*(i+1)*S+GRID*GRID-1)/(GRID*GRID);
        let p=dn(a,r);
        let q=up(b,h);
        let lo=root(q,h,v,true);
        let hi=root(p,r,y,false);
        let mut g=0;
        if lo<=hi && p+dn(lo,lo)<=EDGE {
            let dd=max(0,d(p+dn(lo,lo)));
            let t=up(up(hi,hi),dd);
            g=min(CAP,ceil(t,dn(S-q,S-q+t)));
        }
        // The exact majorization problem is a quadratic polynomial
        // on each bin, in the distance from its upper endpoint.
        let change=goal-g;
        if change>0 && slope<0 && -slope<change &&
            integral*change<slope*slope {return false}
        integral+=2*slope+change;
        slope+=change;
        if integral<0 {return false}
    }
    true
}

fn curve_boxes(){
    let mut todo=vec![([0,AEND,S/10,(16*S+24)/25],0)];
    let(mut n,mut depth)=(0,0);
    while let Some(([a,b,z,w],k))=todo.pop(){
        if curve(a,b,z,w){
            n+=1;depth=max(k,depth);continue
        }
        assert!(k<30,"curve {} {} {} {}",a,b,z,w);
        if 2*(b-a)>7*(w-z) {
            let h=(a+b)/2;
            todo.extend([([a,h,z,w],k+1),([h,b,z,w],k+1)])
        }else{
            let m=(z+w)/2;
            todo.extend([([a,b,z,m],k+1),([a,b,m,w],k+1)])
        }
    }
    println!("Independent stationary curve. {} leaves. Depth {}.",n,depth);
}

fn main(){
    let wanted=std::env::args().nth(1);
    if wanted.as_deref()!=Some("bob"){constants();}
    if wanted.as_deref()!=Some("curve"){
        let n:usize=(0..3).map(certify_bob).sum();
        println!("Independent Bob total {}.",n);
    }
    if wanted.as_deref()!=Some("bob"){curve_boxes();}
    println!("RARE TESTS VERIFIED ({:?}).",wanted.as_deref().unwrap_or("all"));
}
