"use strict";
// Floating-point screening of the channel comparison in transfer.tex.
// R is the coordinate basis, q=(1,1,1)/sqrt(3). Real symmetric matrices
// are listed by entries 00,11,22,12,02,01. P and T are the two positive
// unnormalised conditional X states on Bob, tr(P+T)=1.
// No result from this script enters a proof.

const {sqrt,cos,sin,abs,PI,SQRT1_2,SQRT2}=Math;
const q=[1,1,1].map(x=>x/sqrt(3));
const w=[0,SQRT1_2,-SQRT1_2];
const vec=Array.from({length:3},(_,i)=>[0,1,2].map(j=>(i==j?2:-1)/sqrt(6)));
const f=x=>x>0?x*Math.log(x):0;
const join=(x,y)=>x.map((u,i)=>u+y[i]);
const tr=m=>m[0]+m[1]+m[2];
function bil(x,m,y) {
    return x[0]*(m[0]*y[0]+m[5]*y[1]+m[4]*y[2])
          +x[1]*(m[5]*y[0]+m[1]*y[1]+m[3]*y[2])
          +x[2]*(m[4]*y[0]+m[3]*y[1]+m[2]*y[2]);
}
function negEntropy(m){
    const u=tr(m)/3,a=m[0]-u,b=m[1]-u,c=m[2]-u,[d,e,h]=m.slice(3);
    const p=sqrt((a*a+b*b+c*c+2*(d*d+e*e+h*h))/6);
    if(p<1e-12)return 3*f(u);
    const v=(a*b*c+2*d*e*h-a*d*d-b*e*e-c*h*h)/(2*p**3);
    const h0=Math.acos(Math.min(1,Math.max(-1,v)))/3;
    const t1=2*p*cos(h0),t2=2*p*cos(h0+PI*2/3);
    return f(u+t1)+f(u+t2)+f(u-t1-t2);
}
function old(m){return negEntropy(m)-m.slice(0,3).reduce((a,b)=>a+f(b),0)}
function gram([a,b,c,d,e,h]){
    return [a*a,d*d+b*b,e*e+h*h+c*c,d*e+b*h,a*e,a*d];
}
function param(v){
    const p=gram(v.slice(0,6)),t=gram(v.slice(6,12)),s=1/tr(join(p,t));
    return [p.map(x=>x*s),t.map(x=>x*s)];
}

// Real rank-one A=weight |v><v| and V=sqrt(weight) |q><v|.
function opt(P,T,n,weight=1){
    const B=join(P,T),l=old(P)+old(T)-old(B);
    function target(m,v) {
        const a=bil(q,m,q),b=weight*bil(v,m,v),c=sqrt(weight)*bil(q,m,v);
        const d=tr(m),e=.5*(a+b),s=.5*Math.hypot(a-b,2*c);
        const r=a*(1/3)+b*(1-1/3)+2*sqrt((1/3)*(1-1/3))*c;
        return f(e+s)+f(e-s)+f(d-2*e)-f(r)-f(d-r);
    }
    const ev=v=>target(P,v)+target(T,v)-target(B,v);
    const vals=vec.map(ev);
    let m=Math.min(...vals),k=0;
    if(n) {
        const fn=a=>ev(vec[0].map((x,i)=>x*cos(a)+w[i]*sin(a)));
        const dt=2*PI/n;
        m=1e4;
        for(let i=0;i<n;i++){
            const y=fn(dt*i);
            if(y<m) {m=y;k=dt*i}
        }
        let a=k-dt,b=k+dt;
        for(let i=0;i<46;i++){
            const d=(b-a)/3;
            if(fn(a+d)>fn(b-d))a+=d;else b-=d;
        }
        k=(a+b)/2;m=fn(k);
    }
    return {P,T,B,l,vals,deg:k*180/PI,m,gap:m-l};
}

function minimize(fn,x,scale=.2,reps=200,tol=1e-11){
    const n=x.length;
    const c=Array.from({length:n+1},(_,i)=>x.map((w,j)=>
        w+(i==j?(typeof scale=='number'?scale:scale[j]):0)));
    const map=y=>({y,f:fn(y)}),A=c.map(map);
    const ref=(c,d,k)=>map(c.map((t,j)=>t+k*(d[j]-t)));
    for(let i=0;i<reps;i++){
        A.sort((a,b)=>a.f-b.f);
        if(A[n].f-A[0].f<tol&&i>10)break;
        let last=A[n],v=x.map((_,j)=>A.slice(0,n).reduce((s,w)=>s+w.y[j]/n,0));
        let r=ref(v,last.y,-1);
        if(r.f<A[0].f){
            let t=ref(v,last.y,-2);
            A[n]=r.f<t.f?r:t;
            continue;
        }
        if(r.f<A[n-1].f){A[n]=r;continue}
        let g=ref(v,last.y,r.f<last.f?-.5:.5);
        if(g.f<Math.min(r.f,last.f)){A[n]=g;continue}
        for(let k=1;k<=n;k++)A[k]=ref(A[0].y,A[k].y,.5);
    }
    A.sort((a,b)=>a.f-b.f);
    return A[0];
}

// All real choices V=|q><u| and |u><u| <= A <= Pi.
// u=cos(b)v. A=uu^t+D B D where D has signed square root entries
// sin(b),1 in the v,z basis. B is a rotated effect with eigenvalues
// sin^2(d),sin^2(h).
function optimizeChannel(P,T,N=20,seed=25114,iterations=180){
    const B=join(P,T),e=vec[0],init=opt(P,T,64),theta=init.deg*PI/180,loss=init.l;
    function fn([a,b,c,d,h]){
        const v=e.map((x,i)=>x*cos(a)+w[i]*sin(a));
        const z=e.map((x,i)=>w[i]*cos(a)-x*sin(a));
        const C=cos(c),D=sin(c),t=cos(b),s=sin(b),p=sin(d)**2,r=sin(h)**2;
        const l=1-s*s*(1-p*C*C-r*D*D),k=p*D*D+r*C*C,m=2*C*D*(p-r)*s;
        function u(Q) {
            const x=bil(q,Q,q),y=l*bil(v,Q,v)+k*bil(z,Q,z)+m*bil(v,Q,z);
            const a=t*bil(q,Q,v),L=(x+y)/2,H=Math.hypot(x-y,2*a)/2;
            const b=(x+2*y+2*SQRT2*a)/3;
            return f(L+H)+f(L-H)+f(tr(Q)-x-y)-f(b)-f(tr(Q)-b);
        }
        return (u(P)+u(T)-u(B))/loss-1;
    }
    const u=()=>((seed=seed*16807%2147483647)/2147483647);
    let best={f:init.gap/loss};
    for(let j=0;j<N;j++){
        const x=j==0?[theta,0,0,0,0]:j%3==1?[theta,u()*.05,u()*3,u()*.03,u()*.03]
              :Array.from({length:5},()=>u()*PI);
        const y=minimize(fn,x,j%3==1?[.01,.05,.40,.03,.05]:.2,iterations);
        if(y.f<best.f)best=y;
        if(best.f<-.05)break;
    }
    return {theta,loss,start:init.gap/loss,...best};
}

// Reverse Fisher test. A Jacobi spectral decomposition suffices for screening.
function reverse(B,co=.21359317481778,raw=false){
    let A=[[B[0],B[5],B[4]],[B[5],B[1],B[3]],[B[4],B[3],B[2]]];
    let Q=[[1,0,0],[0,1,0],[0,0,1]];
    for(let r=0;r<10;r++)for(let [i,j] of [[0,1],[2,0],[1,2]]){
        if(abs(A[i][j])<1e-16)continue;
        let h=.5*Math.atan2(2*A[i][j],A[i][i]-A[j][j]),c=cos(h),s=sin(h);
        let rot=H=>{
            for(let z=0;z<3;z++){
                let x=H[z][i],y=H[z][j];H[z][i]=c*x+s*y;H[z][j]=-s*x+c*y;
            }
        };
        rot(A);rot(Q);
        for(let z=0;z<3;z++){
            let x=A[i][z],y=A[j][z];A[i][z]=c*x+s*y;A[j][z]=-s*x+c*y;
        }
    }
    let w=Q[0].map((x,i)=>(x+Q[1][i]+Q[2][i])/sqrt(3));
    let p=(1+2*(B[3]+B[4]+B[5]))/3,ang=p*(1-p);
    let G=Array.from({length:3},()=>[0,0,0]),u=[0,0,0],v=0;
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
        let a=A[i][i],b=A[j][j],m=abs(a-b)<1e-14?(a+b)/2:(a-b)/Math.log(a/b);
        let e=w[i]*w[j]-(i==j?p:0);
        v+=e*e*m;
        for(let k=0;k<3;k++){
            let x=Q[k][i]*Q[k][j];u[k]+=x*e*m;
            for(let l=0;l<3;l++)G[k][l]+=x*m*Q[l][i]*Q[l][j];
        }
    }
    let M=G.map((r,i)=>r.map((x,k)=>(i==k?B[i]/co:0)-x)),d=0;
    for(let i=0;i<3;i++){
        let f=M[i][i];d+=u[i]**2/f;
        for(let j=i+1;j<3;j++){
            let g=M[j][i]/f;u[j]-=g*u[i];
            for(let k=i;k<3;k++)M[j][k]-=g*M[i][k];
        }
    }
    return raw?{A,G,v,p,ang,d,skew:(ang-v)/ang,cost:(ang-v-d)/ang}:(ang-v-d)/ang;
}

function estimate(rec,N=100){
    let {P,T,B,l}=rec,p=bil(q,B,q),pp=bil(q,P,q),xm=2*tr(P)-1;
    let x1=2*pp/p-1,x2=(xm-p*x1)/(1-p);
    let f=s=>{
        let r=sqrt(s);
        return r>=1?Math.LN2:.5*((1+r)*Math.log1p(r)+(1-r)*Math.log1p(-r));
    };
    let k=(x,z)=>f(x*x+z*z)-f(x*x)-f(z*z),m=0,t;
    for(let i=0;i<=N;i++)for(let j=0;j<=N;j++){
        let u=i/N*sqrt(1-x1*x1),v=j/N*sqrt(1-x2*x2);
        let e=k(xm,p*u+(1-p)*v)-p*k(x1,u)-(1-p)*k(x2,v);
        if(e>m){m=e;t=[u,v]}
    }
    return {p,xm,x1,x2,m,t,l,frac:m/l};
}

function screen(N,seed,filter){
    let u=()=>((seed=seed*16807%2147483647)/2147483647),ran=()=>2*u()-1;
    let worst=[],w2=[],cnt=[0,0,0,0,0,0],best=-1e3;
    const start=seed;
    for(let i=0;i<N;i++){
        // A commuting two-block model with a general real perturbation.
        let a=u(),d=u()**1.8,b=1-a,p=u(),r=u(),s=1-u()**2,t=10**(-3*u());
        ran();ran();ran(); // reserved draws in the original design
        let w=1-t,m1=sqrt(s*d*(1-d))*Math.sign(ran()),A=[0,d,1-d,m1,0,0];
        const C=[1,0,0,0,0,0],v=Array.from({length:12},ran),[E,F]=param(v);
        let [P,T]=[[p,r,E],[1-p,1-r,F]].map(([p,r,E])=>
            A.map((x,k)=>w*(p*a*x+r*b*C[k])+t*E[k]));
        let B=join(P,T),y=bil(q,B,q),z=bil(q,P,q),vx=4*(z-y*tr(P))**2/(y*(1-y));
        if((filter&&Math.max(...B.slice(0,3),y)>.68)||vx<1e-11)continue;
        let e0=opt(P,T,0);
        if(filter&&!(2*e0.l<.214*vx))continue;
        cnt[0]++;
        if(e0.gap<=1e-12||(filter&&reverse(B)>=-1e-11))continue;
        cnt[1]++;
        let e1=opt(P,T,60);
        if(e1.gap>1e-12){
            cnt[2]++;
            for(let t=0.7;t>1e-8;t*=.6){
                let e2=opt(P,T,24,1-t);
                if(e2.gap<e1.gap)e1={...e2,t};
                if(e1.gap<=0)break;
            }
            if(e1.gap<=1e-12)continue;
            cnt[3]++;
            let sol=optimizeChannel(P,T,30,i+1043,280);
            let ratio=sol.f;e1.sol=sol;
            if(ratio>0){
                cnt[4]++;
                let check=estimate(e1,32);e1.eval=check;
                cnt[5]+=Number(check.frac>=.95);
            }
            if(ratio>best){best=ratio;w2=[{i,vx,ratio,...e1}]}
        }
        if(worst.length<4||worst[3].gap<e0.gap){
            worst.push({...e0,vx,i});worst.sort((x,y)=>y.gap-x.gap);
            worst=worst.slice(0,4);
        }
    }
    return {N,seed:start,filter,cnt,worst,w2};
}

if(require.main===module){
    console.log(JSON.stringify(screen(55000,31944,false)));
    console.log(JSON.stringify(screen(400000,55902,true)));
}
module.exports={opt,reverse,screen,optimizeChannel,minimize,estimate,param,gram};
