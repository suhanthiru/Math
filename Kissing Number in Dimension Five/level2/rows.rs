// Batched binary64 evaluations of the zonal kernel for exploration.
// Pointer arguments always refer to contiguous C arrays prepared by model.py.
use std::slice;
const L:usize=16;


#[repr(C)]
pub struct Mon { c:f64, idx:[u16;8] }
#[repr(C)]
pub struct Entry { n:i32, m:i32, a:i32, b:i32, p:i32, q:i32, r:i32, s:i32, f:f64 }
// Entry: output index, swapped marker, monomial sum labels a,b,
// power basis indices p,q,r,s, coefficient f.
#[inline(always)]
fn pair(j:i32,k:i32)->usize {
    if j==k { 6 } else {
        let a=j.min(k);
        let b=j.max(k);
        if a==0 { (b-1) as usize } else if a==1 { (b+1) as usize } else { 5 }
    }
}
// Supplied Gram arrays are always packed in 4-point order with harmless padding.
// unions are triples of type (x,y,z,w,l,r) with l,r in {0,1,2}.
#[no_mangle]
pub unsafe extern "C" fn rows(
    npoint:usize,ncol:usize,d1:usize,d2:usize,ng:usize,npoly:usize,
    raw:*const f64,grps:*const i32,offsets:*const i32,mc:*const Mon,
    eo:*const i32,terms:*const Entry,output:*mut f64) {
    let x=slice::from_raw_parts(raw,6*npoint);
    let g=slice::from_raw_parts(grps,6*ng);
    let po=slice::from_raw_parts(offsets,npoly+1);
    let mons=slice::from_raw_parts(mc,po[npoly] as usize);
    let off=slice::from_raw_parts(eo,10);
    let ev=slice::from_raw_parts(terms,off[9] as usize);
    let out=slice::from_raw_parts_mut(output,npoint*ncol);
    let mut acc=vec![[0.;L];ncol];
    let mut pol=vec![[0.;L];npoly];
    let mut powers=vec![[1.;L];8*(d1+1)];
    let mut cheb=vec![[1.;L];2*(d2/2+1)];
    for start in (0..npoint).step_by(L) {
        let cnt=L.min(npoint-start);
        let mut gram=[[1.;L];7];
        for i in 0..cnt { for j in 0..6 { gram[j][i]=x[6*(start+i)+j]; } }
        acc.fill([0.;L]);
        for part in g.chunks_exact(6) {
            let (a,b,c,d)=(part[0],part[1],part[2],part[3]);
            let code=(part[4]*3+part[5]) as usize;
            let un=gram[pair(a,b)]; let vn=gram[pair(c,d)];
            let h1=gram[pair(a,c)]; let h2=gram[pair(a,d)];
            let h3=gram[pair(b,c)]; let h4=gram[pair(b,d)];
            let dp=d1+1;
            if d1>0 {
                for i in 0..L {
                    let p=(h1[i]+h2[i])*0.25; let q=(h1[i]-h2[i])*0.25;
                    let r=(h3[i]+h4[i])*0.25; let s=(h3[i]-h4[i])*0.25;
                    powers[1][i]=p+r; powers[dp+1][i]=p-r;
                    powers[2*dp+1][i]=q+s; powers[3*dp+1][i]=q-s;
                    powers[4*dp+1][i]=0.5*(1.+un[i]); powers[5*dp+1][i]=0.5*(1.-un[i]);
                    powers[6*dp+1][i]=0.5*(1.+vn[i]); powers[7*dp+1][i]=0.5*(1.-vn[i]);
                }
                for r in 0..8 { let off=r*dp;
                    for j in 2..dp { for i in 0..L {
                        powers[off+j][i]=powers[off+j-1][i]*powers[off+1][i];
                    }}
                }
            }
            for r in 0..2 {
                let base=r*(d2/2+1);
                let t=if r==0 {un} else {vn};
                if d2>=2 {
                    for i in 0..L { cheb[base+1][i]=(4.*t[i]+1.)/3.; }
                    for j in 2..=d2/2 { for i in 0..L {
                        cheb[base+j][i]=(2.*cheb[base+1][i])*cheb[base+j-1][i]-cheb[base+j-2][i];
                    }}
                }
            }
            if code==0 || code==1 || code==2 || code==3 || code==6 {
                pol[0]=[1.;L];
            } else {
                for k in 0..npoly {
                    let mut z=[0.;L];
                    for m in &mons[po[k] as usize..po[k+1] as usize] {
                        let [a,b,c,d,e,f,g,h]=m.idx.map(|q|q as usize);
                        let (t0,t1,t2,t3)=(&powers[a],&powers[b],&powers[c],&powers[d]);
                        let (t4,t5,t6,t7)=(&powers[e],&powers[f],&powers[g],&powers[h]);
                        for i in 0..L {
                            let v=((t0[i]*t1[i])*(t2[i]*t3[i]))*((t4[i]*t5[i])*(t6[i]*t7[i]));
                            z[i]=m.c.mul_add(v,z[i]);
                        }
                    }
                    pol[k]=z;
                }
            }
            let weight=if a==c && b==d && part[4]==part[5] {0.5} else {1.0};
            for ent in &ev[off[code] as usize..off[code+1] as usize] {
                let r=&mut acc[ent.n as usize];
                let p=&pol[ent.a as usize];
                let q=&cheb[ent.p as usize];
                let t=&cheb[ent.q as usize];
                if ent.m==0 {
                    for i in 0..L { r[i]=(ent.f*weight).mul_add(p[i]*(q[i]*t[i]),r[i]); }
                } else {
                    let v=&pol[ent.b as usize];
                    let w=&cheb[ent.r as usize];
                    let y=&cheb[ent.s as usize];
                    for i in 0..L { r[i]=(ent.f*weight).mul_add(p[i]*(q[i]*t[i])+v[i]*(w[i]*y[i]),r[i]); }
                }
            }
        }
        // Work in tiles to limit DTLB misses for wide panel output.
        for block in (0..ncol).step_by(96) {
            for i in 0..cnt {
                let k=ncol*(start+i);
                for j in block..ncol.min(block+96) {out[k+j]=acc[j][i];}
            }
        }
    }
}

