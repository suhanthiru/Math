#![allow(non_snake_case)]
// Directed integer evaluation of complete and projected rooted kernel blocks.
// Same Q119 representation and product as the main verifier. No floating point.
#[path = "exact.rs"]
mod ar;
use ar::mul;
use std::slice;
const U:i128=1_i128<<119;
const MAX:usize=12;
type Table=[i128;MAX+1];
fn idx(j:usize,k:usize)->usize {
    let a=j.min(k);let b=j.max(k);
    match a {0=>b-1,1=>b+1,_=>5}
}
fn powers(v:i128)->Table {
    let mut z=[U;MAX+1];
    for j in 1..=MAX {z[j]=mul(z[j-1],v);}
    z
}
fn zonals(t:i128)->Table {
    let mut z=[U;MAX+1];
    z[1]=t;
    for j in 1..MAX {
        let a=j as i128;
        z[j+1]=((2*a+3)*mul(t,z[j])-a*z[j-1])/(a+3);
        assert!(z[j+1].unsigned_abs()<=(U+(1<<24)) as u128);
    }
    z
}
fn projection(t:i128,x:i128,y:i128,u:i128,v:i128,j:i128)->i128 {
    // Divide each mixed input to the last product before multiplying.
    let q=mul(t,mul(x,v))+mul(t,mul(y,u));
    mul(U-mul(t,t),j)-mul(x,u)-mul(y,v)+q
}
fn legs(a:i128,b:i128,c:i128)->Table {
    let mut z=[U;MAX+1];
    z[1]=c;
    let ab=mul(a,b);
    for j in 1..4 {
        let l=j as i128;
        z[j+1]=((2*l+1)*mul(c,z[j])-l*mul(ab,z[j-1]))/(l+1);
        assert!(z[j+1].unsigned_abs()<=(U+(1<<24)) as u128);
    }
    z
}
fn factor(i:usize,j:usize,k:usize,s:i128,t:&Table,x:&Table,y:&Table)->i128 {
    let a=mul(x[j],y[k]);
    let q=if j==k {a} else {a+s*mul(x[k],y[j])};
    // The basis polynomial is divided by 2 throughout.
    mul(t[i],q/2)
}

#[no_mangle]
pub unsafe extern "C" fn auxiliary(m:usize,n:usize,np:usize,nc:usize,nb:usize,
    inptr:*const i128,blk:*const i32,basis:*const i32,output:*mut i128) {
    assert!((5..=64).contains(&n));
    let data=slice::from_raw_parts(inptr,7*m);
    let specs=slice::from_raw_parts(blk,8*np);
    let F=slice::from_raw_parts(basis,3*nb);
    let acc=slice::from_raw_parts_mut(output,nc);
    let c2=2*U/((n-2)*(n-3)) as i128;
    let c3=U/(n-3) as i128;
    let mut f=vec![0_i128;nb];
    let mut g=f.clone();
    let mut left=f.clone();
    let mut right=f.clone();
    for row in data.chunks_exact(7) {
        let w=row[6];
        assert!((0..U).contains(&w));
        let P=[0,1,2,3,4,5].map(|i|powers(row[i]));
        let Z=[0,1,2,3,4,5].map(|i|zonals(row[i]));
        for (i,j,k,l) in [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)] {
            let [e,h,x,y,u,v]=[idx(i,j),idx(k,l),idx(i,k),idx(j,k),idx(i,l),idx(j,l)];
            let t=row[e];
            let a=projection(t,row[x],row[y],row[x],row[y],U);
            let b=projection(t,row[u],row[v],row[u],row[v],U);
            let c=projection(t,row[x],row[y],row[u],row[v],row[h]);
            let ap=powers(a);let bp=powers(b);let leg=legs(a,b,c);
            let weights=[U/4,(U+t)/4,(U-2*t)/4,mul((U+t)/2,(U-2*t)/2)];
            let scales=weights.map(|v|mul(v,w));
            for spec in specs.chunks_exact(8) {
                // Records: harmonic flag, order, multiplier, sign,
                // offset dimension, full dimension, basis start, result start.
                let full=spec[0]!=0;
                let order=spec[1] as usize;
                let mode=spec[2] as usize;
                let sign=spec[3] as i128;
                let offset=spec[4] as usize;
                let dim=spec[5] as usize;
                let basis=spec[6] as usize;
                let mut dest=spec[7] as usize;
                assert!(order<=if full {MAX}else{4} && (sign==1||sign== -1) && offset<=dim);
                let weight=scales[mode];
                if weight==0 {continue}
                let mut id=0_i128;
                if full {
                    id=mul(c2,2*(U+sign*Z[e][order]));
                    for p in 0..offset {f[p]=P[e][p]/2;}
                }
                let (qa,qb,qc)=if full {(c3,c3,Z[h][order])}
                       else {(mul(c3,ap[order]),mul(c3,bp[order]),leg[order])};
                let (aa,bb)=if full {(mul(c3,Z[x][order]+sign*Z[y][order]),mul(c3,Z[u][order]+sign*Z[v][order]))}
                       else {(0,0)};
                for p in offset..dim {
                    let r=(basis+p)*3;
                    let (m,d,h)=(F[r] as usize,F[r+1] as usize,F[r+2] as usize);
                    f[p]=factor(m,d,h,sign,&P[e],&P[x],&P[y]);
                    g[p]=factor(m,d,h,sign,&P[e],&P[u],&P[v]);
                    left[p]=mul(qa,f[p])+mul(qc,g[p]);
                    right[p]=mul(qb,g[p])+mul(qc,f[p]);
                }
                for p in 0..offset {
                    let fp=mul(weight,f[p]);
                    for q in p..offset {
                        acc[dest]+=mul(fp,mul(id,f[q]));
                        dest+=1;
                    }
                    for q in offset..dim {
                        acc[dest]+=mul(fp,mul(aa,f[q])+mul(bb,g[q]));
                        dest+=1;
                    }
                }
                for p in offset..dim {
                    let fp=mul(weight,f[p]);let gp=mul(weight,g[p]);
                    for q in p..dim {
                        acc[dest]+=mul(fp,left[q])+mul(gp,right[q]);
                        dest+=1;
                    }
                }
            }
        }
    }
}
