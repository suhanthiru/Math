// Fixed-point witness verifier. Sign-magnitude product rounded toward zero.
// Inputs are exact multiples of 2^-119. All intermediary factors have magnitude
// < 2, except raw additions at q construction and final accumulation.
// Compile with overflow checks. All proof runs also test the multiplication routine.
use std::slice;
use std::ffi::c_int;
const B:u32=119;
const UNIT:i128=1<<B;

#[inline(always)]
pub(crate) fn mul(x:i128,y:i128)->i128 {
    let sign=(x^y)>>127;
    let a=x.unsigned_abs();
    let b=y.unsigned_abs();
    let al=(a as u64) as u128; let bl=(b as u64) as u128;
    let ah=a>>64; let bh=b>>64;
    let r=(((al*bl)>>64) + al*bh + bl*ah)>>(B-64);
    let z=(((ah*bh)<<(128-B))+r) as i128;
    (z^sign)-sign
}
#[inline(always)]
fn pair(j:i32,k:i32)->usize {
    if j==k { 6 } else {
        let a=j.min(k);
        let b=j.max(k);
        if a==0 { (b-1) as usize } else if a==1 { (b+1) as usize } else { 5 }
    }
}
// Python preconstructs a product DAG on q[0..8] at each input.
// Operation index 0 represents 1. Indices 1-8 represent q.
#[repr(C)]
#[derive(Clone,Copy)]
pub struct Product { a:u32,b:u32 }
#[repr(C)]
#[derive(Clone,Copy)]
pub struct Term { c:i128, k:i64, dummy:i64 }
#[repr(C)]
#[derive(Clone,Copy)]
pub struct Cell { dest:i32, p:i32, l:i32,r:i32, q:i32 }
#[no_mangle]
pub unsafe extern "C" fn checkmul(n:usize,xs:*const i128,ys:*const i128,res:*mut i128) {
  for i in 0..n { *res.add(i)=mul(*xs.add(i),*ys.add(i)); }
}
#[no_mangle]
pub unsafe extern "C" fn moment(
    np:usize,nc:usize,m:usize,ng:usize,npol:usize,nprod:usize,
    pts:*const i128,groups:*const i32,prod:*const Product,po:*const i32,terms:*const Term,
    ends:*const i32,cells:*const Cell,output:*mut i128) -> c_int {
    let points=slice::from_raw_parts(pts,7*np);
    let g=slice::from_raw_parts(groups,6*ng);
    let dag=slice::from_raw_parts(prod,nprod);
    let off=slice::from_raw_parts(po,npol+1);
    let terms=slice::from_raw_parts(terms,off[npol] as usize);
    let eo=slice::from_raw_parts(ends,10);
    let cells=slice::from_raw_parts(cells,eo[9] as usize);
    let acc=slice::from_raw_parts_mut(output,nc);
    let mut mon=vec![UNIT;9+nprod];
    let mut z=vec![0_i128;npol];
    let mut u=vec![UNIT;m+1];
    let mut v=vec![UNIT;m+1];
    for point in points.chunks_exact(7) {
        let w=point[6];
        if w<0 || w>=UNIT { return 1 }
        let t=[point[0],point[1],point[2],point[3],point[4],point[5],UNIT];
        for part in g.chunks_exact(6) {
            let (a,b,c,d)=(part[0],part[1],part[2],part[3]);
            let code=(part[4]*3+part[5]) as usize;
            let x=t[pair(a,b)]; let y=t[pair(c,d)];
            let h1=t[pair(a,c)]; let h2=t[pair(a,d)];
            let h3=t[pair(b,c)]; let h4=t[pair(b,d)];
            if (x|y|h1|h2|h3|h4)&3!=0 {return 2}
            mon[1]=(h1+h2+h3+h4)/4; mon[2]=(h1+h2-h3-h4)/4;
            mon[3]=(h1-h2+h3-h4)/4; mon[4]=(h1-h2-h3+h4)/4;
            mon[5]=(UNIT+x)/2;mon[6]=(UNIT-x)/2;
            mon[7]=(UNIT+y)/2;mon[8]=(UNIT-y)/2;
            for j in 1..=m {
                u[j]=mul(u[j-1],x); v[j]=mul(v[j-1],y);
            }
            if part[4]==0 {
                // empty row interacts only with the trivial representation
                z[0]=terms[0].c;
            } else {
                for (i,t) in dag.iter().enumerate() {
                    mon[9+i]=mul(mon[t.a as usize],mon[t.b as usize]);
                }
                for j in 0..npol {
                    let mut val=0;
                    for term in &terms[off[j] as usize..off[j+1] as usize] {
                        val+=mul(term.c,mon[term.k as usize]);
                    }
                    z[j]=val;
                }
            }
            let isdiag=part[4]==part[5] && a==c && b==d;
            for el in &cells[eo[code] as usize..eo[code+1] as usize] {
                let l=el.l as usize;
                let r=el.r as usize;
                let mut v0=mul(z[el.p as usize],mul(u[l],v[r]));
                if el.q>=0 && !isdiag {
                    v0+=mul(z[el.q as usize],mul(v[l],u[r]));
                }
                acc[el.dest as usize]+=mul(w,v0);
            }
        }
    }
    0
}
