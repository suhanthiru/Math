// Parallel residue arithmetic for *integer* sums on small dyadic grids.
// Each lane represents R x mod p, R=65536, p odd < 32768.
// Compile only on x86_64 with AVX2. All buffer sizes are set in gridcheck.py.
use std::arch::x86_64::*;
use std::slice;
type V=__m256i;
type Raw=[u16;16];
#[inline(always)]
unsafe fn read(v:&Raw)->V { _mm256_loadu_si256(v.as_ptr() as *const V) }
#[inline(always)]
unsafe fn add(a:V,b:V,p:V)->V {
    let x=_mm256_add_epi16(a,b);
    // x < 2p < R, min unsigned(x,x-p mod R) = x mod p.
    _mm256_min_epu16(x,_mm256_sub_epi16(x,p))
}
#[inline(always)]
unsafe fn mul(a:V,b:V,p:V,iv:V)->V {
    // m = ab / p mod R.  The equal low halves cancel.
    // h=(ab-mp)/R lies in (-p,p/2). The unsigned minimum is h mod p.
    let m=_mm256_mullo_epi16(_mm256_mullo_epi16(a,b),iv);
    let h=_mm256_sub_epi16(_mm256_mulhi_epu16(a,b),_mm256_mulhi_epu16(m,p));
    _mm256_min_epu16(h,_mm256_add_epi16(h,p))
}

#[no_mangle]
pub unsafe extern "C" fn residue_test(n:usize,pi:*const Raw,a:*const Raw,b:*const Raw,v:*mut Raw) {
    let p=read(&*pi);let iv=read(&*pi.add(1));
    for i in 0..n {
        let x=read(&*a.add(i));let y=read(&*b.add(i));
        _mm256_storeu_si256(v.add(2*i) as *mut V,add(x,y,p));
        _mm256_storeu_si256(v.add(2*i+1) as *mut V,mul(x,y,p,iv));
    }
}

#[no_mangle]
pub unsafe extern "C" fn sum_grid(
    n:usize,ns:usize,np:usize,nc:usize,nm:usize,
    pi:*const Raw,init:*const Raw,steps:*const [u32;2],off:*const u32,
    coeff:*const Raw,wherein:*const u32,output:*const [u32;2],buf:*mut Raw
){
    let p=read(&*pi);let iv=read(&*pi.add(1));
    let input=slice::from_raw_parts(init,12*n);
    let mult=slice::from_raw_parts(steps,ns);
    let offset=slice::from_raw_parts(off,np+1);
    let c=slice::from_raw_parts(coeff,nm);
    let idx=slice::from_raw_parts(wherein,nm);
    let target=slice::from_raw_parts(output,nc);
    let z=_mm256_setzero_si256();
    let mut mon=vec![z;11+ns];
    let mut pol=vec![z;np];
    let mut acc=vec![z;nc];
    for row in input.chunks_exact(12) {
        for j in 0..11 { mon[j]=read(&row[j]); }
        let w=read(&row[11]);
        for (i,&[l,r]) in mult.iter().enumerate() {
            mon[11+i]=mul(mon[l as usize],mon[r as usize],p,iv);
        }
        for (i,t) in pol.iter_mut().enumerate() {
            let mut a=z;
            for k in offset[i] as usize..offset[i+1] as usize {
                let b=mul(read(&c[k]),mon[idx[k] as usize],p,iv);
                a=add(a,b,p);
            }
            *t=mul(a,w,p,iv);
        }
        for (q,&[l,r]) in target.iter().enumerate() {
            let b=mul(pol[l as usize],mon[r as usize],p,iv);
            acc[q]=add(acc[q],b,p);
        }
    }
    for (i,&x) in acc.iter().enumerate(){_mm256_storeu_si256(buf.add(i) as *mut V,x);}
}
