// Fast value and reverse derivative of a fixed dual polynomial at a batch of Gram matrices.
// No role in the exact verification.
use std::slice;
const L:usize=8;
type Lane=[f64;L];

#[repr(C)]
pub struct Node {a:u32,b:u32}
#[repr(C)]
pub struct Term {c:f64,ind:u32,poly:u32}
#[repr(C)]
pub struct Weight {c:f64,id:u32,a:u16,b:u16}

#[inline(always)]
fn ip(j:usize,k:usize)->usize {
    if j==k{return 6;}
    let a=j.min(k);
    let b=j.max(k);
    if a==0 {b-1} else if a==1 {b+1} else {5}
}
#[no_mangle]
pub unsafe extern "C" fn backprop(
    ns:usize,deg:usize,nparts:usize,nmon:usize,nterm:usize,npol:usize,
    x0:*const f64,gr:*const u32,nodes:*const Node,terms:*const Term,
    offsets:*const u32,weights:*const Weight,out:*mut f64) {
    let x=slice::from_raw_parts(x0,ns*6);
    let g=slice::from_raw_parts(gr,nparts*6);
    let dag=slice::from_raw_parts(nodes,nmon);
    let pol=slice::from_raw_parts(terms,nterm);
    let offsets=slice::from_raw_parts(offsets,10);
    let wf=slice::from_raw_parts(weights,offsets[9] as usize);
    let res=slice::from_raw_parts_mut(out,ns*7);
    let mut t=vec![[1.;L];2*(deg+1)];
    let mut dt=vec![[0.;L];2*(deg+1)];
    let mut p=vec![[1.;L];nmon+9];
    let mut dp=vec![[0.;L];nmon+9];
    let mut z=vec![[0.;L];npol];
    let mut dz=vec![[0.;L];npol];
    for start in (0..ns).step_by(L) {
        let lim=L.min(ns-start);
        let mut gram=[[1.;L];7];
        let mut grad=[[0.;L];7];
        let mut score=[0.;L];
        for i in 0..lim{ for j in 0..6{gram[j][i]=x[6*(start+i)+j];} }
        for part in g.chunks_exact(6){
            let a=part[0] as usize;let b=part[1] as usize;let c=part[2] as usize;let d=part[3] as usize;
            let idx=[ip(a,b),ip(c,d),ip(a,c),ip(a,d),ip(b,c),ip(b,d)];
            let code=(part[4]*3+part[5]) as usize;
            let equal=part[4]==part[5] && a==c && b==d;
            let f=if equal{0.5}else{1.};
            let u=gram[idx[0]];let v=gram[idx[1]];
            for i in 0..L{
                let ac=gram[idx[2]][i];let ad=gram[idx[3]][i];
                let bc=gram[idx[4]][i];let bd=gram[idx[5]][i];
                p[1][i]=0.25*(ac+ad+bc+bd);p[2][i]=0.25*(ac+ad-bc-bd);
                p[3][i]=0.25*(ac-ad+bc-bd);p[4][i]=0.25*(ac-ad-bc+bd);
                p[5][i]=0.5*(1.+u[i]);p[6][i]=0.5*(1.-u[i]);
                p[7][i]=0.5*(1.+v[i]);p[8][i]=0.5*(1.-v[i]);
            }
            for (a,x) in [(0,u),(deg+1,v)]{
                if deg==0 {continue}
                for i in 0..L{t[a+1][i]=(4.*x[i]+1.)/3.;dt[a+1][i]=4./3.}
                for j in (a+2)..=(a+deg){for i in 0..L{
                    dt[j][i]=2.*(dt[a+1][i]*t[j-1][i]+t[a+1][i]*dt[j-1][i])-dt[j-2][i];
                    t[j][i]=2.*t[a+1][i]*t[j-1][i]-t[j-2][i];
                }}
            }
            for (k,op) in dag.iter().enumerate(){
                let l=p[op.a as usize];let r=p[op.b as usize];
                for i in 0..L{p[k+9][i]=l[i]*r[i];}
            }
            z.fill([0.;L]);
            for t0 in pol {
                let zz=&mut z[t0.poly as usize];
                let m=&p[t0.ind as usize];
                for i in 0..L{zz[i]=t0.c.mul_add(m[i],zz[i]);}
            }
            let mut du:Lane=[0.;L];let mut dv:Lane=[0.;L];
            dz.fill([0.;L]);
            for elt in &wf[offsets[code] as usize..offsets[code+1] as usize]{
                let l=elt.a as usize;let r=elt.b as usize;let id=elt.id as usize;
                let scale=elt.c*f;
                let vals=z[id];let ad=&mut dz[id];
                let l0=t[l];let r0=t[r];let l1=dt[l];let r1=dt[r];
                for i in 0..L{
                    let mass=scale*vals[i];
                    du[i]=mass.mul_add(l1[i]*r0[i],du[i]);
                    dv[i]=mass.mul_add(l0[i]*r1[i],dv[i]);
                    ad[i]=scale.mul_add(l0[i]*r0[i],ad[i]);
                }
            }
            for (y,q) in z.iter().zip(dz.iter()){
                for i in 0..L{score[i]=y[i].mul_add(q[i],score[i]);}
            }
            dp.fill([0.;L]);
            for t0 in pol{
                let dd=&mut dp[t0.ind as usize];
                let y=&dz[t0.poly as usize];
                for i in 0..L{dd[i]=t0.c.mul_add(y[i],dd[i]);}
            }
            for (k,op) in dag.iter().enumerate().rev(){
                let a=op.a as usize;let b=op.b as usize;
                let dd=dp[k+9];let u=p[a];let v=p[b];
                let l=&mut dp[a];
                for i in 0..L{l[i]=dd[i].mul_add(v[i],l[i]);}
                let r=&mut dp[b];
                for i in 0..L{r[i]=dd[i].mul_add(u[i],r[i]);}
            }
            for i in 0..L{
                let a=0.25*dp[1][i];let b=0.25*dp[2][i];let c=0.25*dp[3][i];let d=0.25*dp[4][i];
                grad[idx[0]][i]+=du[i]+0.5*(dp[5][i]-dp[6][i]);
                grad[idx[1]][i]+=dv[i]+0.5*(dp[7][i]-dp[8][i]);
                grad[idx[2]][i]+=a+b+c+d;
                grad[idx[3]][i]+=a+b-c-d;
                grad[idx[4]][i]+=a-b+c-d;
                grad[idx[5]][i]+=a-b-c+d;
            }
        }
        for i in 0..lim{
            res[(start+i)*7]=score[i];
            for j in 0..6{res[(start+i)*7+j+1]=grad[j][i];}
        }
    }
}
