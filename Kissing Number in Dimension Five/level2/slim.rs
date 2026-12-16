// Optional compressed host support for large sample searches.
// Store the sign and exponent of binary64 with 29 explicit bits of mantissa.
// Excluded from exact certificate checks.
use std::slice;
const LANES:usize=16;
#[inline(always)]
fn value(hi:u32, lo:u8) -> f64 {
    f64::from_bits(((hi as u64)<<32)|((lo as u64)<<24))
}
#[no_mangle]
pub unsafe extern "C" fn compress(n:usize,x:*const f64,hi:*mut u32,lo:*mut u8) {
    let x=slice::from_raw_parts(x,n);
    let hi=slice::from_raw_parts_mut(hi,n);
    let lo=slice::from_raw_parts_mut(lo,n);
    for i in 0..n {
        let q=x[i].to_bits().wrapping_add(1<<23);
        hi[i]=(q>>32) as u32;lo[i]=(q>>24) as u8;
    }
}
#[no_mangle]
pub unsafe extern "C" fn product(m:usize,n:usize,mode:usize,hi:*const u32,lo:*const u8,v:*const f64,y:*mut f64) {
    let hi=slice::from_raw_parts(hi,m*n);
    let lo=slice::from_raw_parts(lo,m*n);
    let v=slice::from_raw_parts(v,if mode==0 {n}else{m});
    let y=slice::from_raw_parts_mut(y,if mode==0 {m}else{n});
    let end=(n/LANES)*LANES;
    if mode==0 {
        for i in 0..m {
            let p=i*n;
            let a=&hi[p..p+n];let b=&lo[p..p+n];
            let mut z=[0.;LANES];
            for j in (0..end).step_by(LANES) {
                for k in 0..LANES {
                    z[k]=value(a[j+k],b[j+k]).mul_add(v[j+k],z[k]);
                }
            }
            let mut r=z.iter().sum::<f64>();
            for j in end..n { r+=value(a[j],b[j])*v[j]; }
            y[i]=r;
        }
    } else {
        y.fill(0.);
        for i in 0..m {
            let p=i*n;
            let a=&hi[p..p+n];let b=&lo[p..p+n];
            let w=v[i];
            for j in 0..n {
                y[j]=value(a[j],b[j]).mul_add(w,y[j]);
            }
        }
    }
}
