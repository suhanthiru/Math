"use strict";
// Two unnormalised complex 3 by 3 inputs. Entry order diagonal,
// real 12,20,01 then imaginary 12,20,01. Compare channel losses in nats.
// These are numerical upper bounds on the infimum over channels only.
const {sqrt,cos,sin,abs,PI,SQRT1_2,SQRT2,hypot}=Math;
const {minimize}=require("./channel.js");
const qr=[1,1,1].map(x=>x/sqrt(3));
const er=[2,-1,-1].map(x=>x/sqrt(6)),wr=[0,SQRT1_2,-SQRT1_2];
const f=x=>x>0?x*Math.log(x):0;
const add=(x,y)=>x.map((u,i)=>u+y[i]);
const tr=m=>m[0]+m[1]+m[2];
function bil(x,m,y) {
    return x[0]*(m[0]*y[0]+m[5]*y[1]+m[4]*y[2])
          +x[1]*(m[5]*y[0]+m[1]*y[1]+m[3]*y[2])
          +x[2]*(m[4]*y[0]+m[3]*y[1]+m[2]*y[2]);
}
function change(m) {
    // The real orthogonal basis q,e,w has determinant +1. The three
    // independent imaginary entries therefore transform as a vector.
    return [bil(qr,m,qr),bil(er,m,er),bil(wr,m,wr),
            bil(er,m,wr),bil(wr,m,qr),bil(qr,m,er),
            ...[qr,er,wr].map(v=>m[6]*v[0]+m[7]*v[1]+m[8]*v[2])];
}
function negEntropy(m){
    const u=tr(m)/3,a=m[0]-u,b=m[1]-u,c=m[2]-u;
    const [d,e,h,k,l,j]=m.slice(3);
    const x=d*d+k*k,y=e*e+l*l,z=h*h+j*j;
    const p=sqrt((a*a+b*b+c*c+2*(x+y+z))/6);
    if(p<1e-12)return 3*f(u);
    const v=(a*b*c+2*((d*e-k*l)*h-(k*e+d*l)*j)-a*x-b*y-c*z)/(2*p**3);
    const h0=Math.acos(Math.min(1,Math.max(-1,v)))/3;
    const t1=2*p*cos(h0),t2=2*p*cos(h0+PI*2/3);
    return f(u+t1)+f(u+t2)+f(u-t1-t2);
}
function old(m){return negEntropy(m)-f(m[0])-f(m[1])-f(m[2])}
function gram([a,b,c,d,e,h,k,l,j]){
    // Rows are (a,0,0), (d+i k,b,0), (e+i l,h+i j,c).
    return [a*a,d*d+b*b+k*k,e*e+h*h+c*c+l*l+j*j,d*e+k*l+b*h,a*e,a*d,
            k*e-d*l-b*j,a*l,-a*k];
}
function param(v){
    const p=gram(v.slice(0,9)),t=gram(v.slice(9,18)),s=1/tr(add(p,t));
    return [p.map(x=>x*s),t.map(x=>x*s)];
}

// In q,e,w coordinates let v=(cos a,exp(i b) sin a), and put
// u=cos(t)exp(i g)v, V=|q><u|, A=uu^*+D B D as for real inputs.
// B is now Hermitian, with relative phase phi for its two coordinates.
// m is in q,e,w coordinates.
function target(m,[a,t,c,d,h,b,g,phi]){
    const [x,y,z,YZ,ZX,XY,K,L,J]=m;
    const ca=cos(a),sa=sin(a),ct=cos(t),st=sin(t),C=cos(c),S=sin(c);
    const p=sin(d)**2,r=sin(h)**2;
    const lv=1-st*st*(1-p*C*C-r*S*S),lw=p*S*S+r*C*C,lc=2*C*S*(p-r)*st;
    const A=YZ*cos(b)-K*sin(b),H=K*cos(b)+YZ*sin(b);
    const vv=ca*ca*y+sa*sa*z+2*ca*sa*A;
    const vw=ca*sa*(z-y)+(ca*ca-sa*sa)*A;
    const ax=lv*vv+lw*(y+z-vv)+lc*(vw*cos(phi)-H*sin(phi));
    const re=ct*(ca*(XY*cos(g)-J*sin(g))+sa*(ZX*cos(g+b)+L*sin(g+b)));
    const im=ct*(ca*(J*cos(g)+XY*sin(g))+sa*(ZX*sin(g+b)-L*cos(g+b)));
    const w=(x+ax)/2,U=hypot(x-ax,2*re,2*im)/2;
    const prob=(x+2*ax+2*SQRT2*re)/3;
    return f(w+U)+f(w-U)+f(y+z-ax)-f(prob)-f(x+y+z-prob);
}
function build(P,T){
    const B=add(P,T),loss=old(P)+old(T)-old(B);
    const M=change(P),N=change(T),U=change(B);
    function ev(x){return target(M,x)+target(N,x)-target(U,x)}
    const p=U[0],vx=4*(M[0]-p*tr(P))**2/(p*(1-p));
    const sets=[0,2*PI/3,-2*PI/3].map(a=>[a,0,0,0,0,0,0,0]);
    // A=0 simply stores the binary q outcome. V=0,A=Pi/2 is also tested.
    sets.push([0,PI/2,0,0,0,0,0,0],[0,PI/2,0,PI/4,PI/4,0,0,0]);
    const fixed=sets.map(ev),best=Math.min(...fixed);
    return {P,T,p,vx,loss,fixed,best,x:sets[fixed.indexOf(best)],ev};
}
function fit(data,seed,reps=20,its=360,stop=-.05){
    const {loss,x,best,ev}=data,fn=z=>ev(z)/loss-1;
    let ans={y:x,f:best/loss-1};
    let u=()=>((seed=seed*16807%2147483647)/2147483647);
    for(let i=0;i<reps;i++){
        let s=i%3===1?[.02,.08,.36,.05,.10,.02,.02,.36]:.25;
        const init=i===0?x:i%3===1?ans.y.map((z,j)=>z+(2*u()-1)*s[j]*.5)
          :Array.from({length:8},()=>u()*2*PI);
        const r=minimize(fn,init,s,its,1e-12);
        if(r.f<ans.f)ans=r;
        if(ans.f<stop)break;
    }
    return ans;
}
function screen(N=160000,seed=534560){
    const counts=[0,0,0,0,0],remaining=[],worst=[],start=seed;
    const u=()=>((seed=seed*16807%2147483647)/2147483647),ran=()=>2*u()-1;
    for(let i=0;i<N;i++){
        const a=u(),d=u()**1.8,b=1-a,p=u(),r=u(),s=1-u()**2;
        const t=i%4===0?1:10**(-3*u());
        const ang=i%4===1?.015*ran()+PI*Math.round(u()):PI*ran();
        const m=sqrt(s*d*(1-d)),A=[0,d,1-d,m*cos(ang),0,0,m*sin(ang),0,0];
        const C=[1,0,0,0,0,0,0,0,0];
        const [E,F]=param(Array.from({length:18},ran));
        const [P,T]=[[p,r,E],[1-p,1-r,F]].map(([p,r,E])=>
            A.map((x,k)=>(1-t)*(p*a*x+r*b*C[k])+t*E[k]));
        const z=build(P,T);
        if(z.vx<1e-11||z.loss<1e-12)continue;
        counts[0]++;
        if(z.best<=z.loss+1e-12)continue;
        counts[1]++;
        if(2*z.loss<.214*z.vx)counts[2]++;
        let sol=fit(z,1043+i,15,320);
        if(sol.f>0){
            counts[3]++;
            sol=fit(z,169132+i,70,840);
            if(sol.f>0){
                counts[4]++;
                remaining.push({i,...z,sol});
            }
        }
        if(worst.length<6||worst[5].sol.f<sol.f){
            worst.push({i,...z,sol});worst.sort((x,y)=>y.sol.f-x.sol.f);
            worst.splice(6);
        }
    }
    return {N,seed:start,counts,remaining,worst};
}
if(require.main===module)console.log(JSON.stringify(screen()));
module.exports={build,fit,screen,target,gram,param,change,negEntropy};
