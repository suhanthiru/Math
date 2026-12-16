// Joint spherical code search. Run from project directory with Node >= 20.
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
import path from 'node:path';
export const source = fileURLToPath(import.meta.url);
export const dir = path.dirname(source);
const N=41,M=N*5,E=N*(N-1)/2;
const vec = n => new Float64Array(n);

let state = 3501247;
export const rand = () => (state = (Math.imul(1664525,state)+1013904223)>>>0)/4294967296;
export function rnd5() {
  const a = Array.from({length:5},()=>rand()*2-1);
  const b = Math.hypot(...a);
  return b>1||b===0?rnd5():a.map(v=>v/b);
}
export function dot(x,y) {
  let s=0;
  for(let j=0;j<x.length;j++) s+=x[j]*y[j];
  return s;
}

// Cohn and Rajagopal, arXiv:2412.00937, Section 2. Use integer scale sqrt(200).
export function integerSeed(name) {
  let a=[];
  for(let i=0;i<5;i++) for(let j=0;j<i;j++) for(let s of [-10,10]) for(let t of [-10,10]) {
    let x=[0,0,0,0,0]; x[i]=s;x[j]=t;a.push(x);
  }
  if(['L','R'].includes(name)) {
    a=a.filter(x=>x[4]!==10);
    for(let i=0;i<4;i++) for(let v of [-5,5]) {
      let x=[v,v,v,v,10];x[i]=-v;a.push(x);
    }
  }
  if(['Q','R'].includes(name)) {
    a=a.filter(x=>x.reduce((a,b)=>a+b,0)<=0);
    a=a.concat(a.filter(x=>x.reduce((a,b)=>a+b,0)===-20).map(x=>x.map(t=>t+8)));
  }
  assert.equal(a.length,40);
  let antipodal=0, contacts=0;
  for(let [i,x] of a.entries()) {
    assert.equal(dot(x,x),200);
    for(let j=0;j<i;j++) {
      const c=dot(x,a[j]);
      assert(c<=100);
      antipodal+=+(c===-200);
      contacts+=+(c===100);
    }
  }
  assert.equal(antipodal,{D:20,L:12,Q:10,R:6}[name]);
  assert.equal(contacts,240);
  return a;
}
export function seed(name) {
  return integerSeed(name).map(x=>x.map(t=>t/Math.sqrt(200)));
}

function norms(x,u,r) {
  for(let i=0;i<M;i+=5) {
    let z=0;for(let k=0;k<5;k++) z+=x[i+k]*x[i+k];
    z=r[i/5]=1/Math.sqrt(z);
    for(let k=0;k<5;k++) u[i+k]=x[i+k]*z;
  }
}
export function rows(x) {
  return Array.from({length:N},(_,i)=>Array.from(x.slice(i*5,i*5+5)));
}
export function normalize(x) {
  const y=vec(M); norms(x,y,vec(N)); return y;
}
export function summary(x) {
  const a=rows(normalize(x)),pairs=[];
  for(let i=0;i<N;i++) for(let j=0;j<i;j++) pairs.push([dot(a[i],a[j]),i,j]);
  pairs.sort((a,b)=>b[0]-a[0]);
  return {max:pairs[0][0],over:pairs.filter(([c])=>c>.5).length,pairs};
}

// beta=0 uses half the sum of squared excesses above 0.5.
// beta>0 uses log(sum exp(beta * c_ij))/beta with a max shift.
const u=vec(M),r=vec(N),c=vec(E);
export function evaluate(x,g,beta) {
  norms(x,u,r);
  let z=0,h=-Infinity;
  for(let i=5;i<M;i+=5) for(let j=0;j<i;j+=5) {
    const q=u[i]*u[j]+u[i+1]*u[j+1]+u[i+2]*u[j+2]+u[i+3]*u[j+3]+u[i+4]*u[j+4];
    c[z++]=q;
    h=Math.max(h,q);
  }
  g.fill(0);z=0;
  let sum=0;
  for(let i=5;i<M;i+=5) for(let j=0;j<i;j+=5) {
    const t=c[z++];
    let w;
    if(beta===0) {
      if(t<=.5) continue;
      w=t-.5; sum+=w*w/2;
    } else {
      const l=beta*(t-h);
      if(l < -50) continue;
      w=Math.exp(l);sum+=w;
    }
    for(let k=0;k<5;k++) {
      g[i+k]+=u[j+k]*w;
      g[j+k]+=u[i+k]*w;
    }
  }
  const f=beta?h+Math.log(sum)/beta:sum;
  const a=beta?1/sum:1;
  for(let i=0;i<M;i+=5) {
    let GU=0;for(let k=0;k<5;k++) GU+=u[i+k]*g[i+k];
    const s=a*r[i/5];
    for(let k=0;k<5;k++) g[i+k]=s*(g[i+k]-GU*u[i+k]);
  }
  return f;
}

function axpy(a,b,z) {
  for(let k=0;k<a.length;k++) a[k]+=b[k]*z;
}

export function minimize(init,beta,iters,fn=evaluate) {
  // Unconstrained L-BFGS on 205 variables, normalizing rows in fn.
  const H=8,m=init.length,vs=Array.from({length:H},()=>vec(m)),vy=vs.map(()=>vec(m));
  const rho=vec(H),alpha=vec(H),d=vec(m);
  let x=init.slice(),y=vec(m),g=vec(m),w=vec(m);
  let value=fn(x,g,beta),len=0,ptr=0,gamma=beta?Math.min(8,50/beta):.3;
  for(let it=0;it<iters;it++) {
    d.set(g);
    for(let k=0;k<len;k++) {
      const h=(ptr+H-1-k)%H;
      alpha[h]=rho[h]*dot(vs[h],d);
      axpy(d,vy[h],-alpha[h]);
    }
    for(let i=0;i<m;i++) d[i]*=gamma;
    for(let k=len-1;k>=0;k--) {
      const h=(ptr+H-1-k)%H;
      axpy(d,vs[h],alpha[h]-rho[h]*dot(vy[h],d));
    }
    const slope=dot(d,g);
    if(!(slope>1e-19)) break;
    let step=1,f;
    do {
      y.set(x);axpy(y,d,-step);
      f=fn(y,w,beta);
      if(Number.isFinite(f)&&f<=value-1e-4*step*slope) break;
      step*=.5;
    } while(step>1e-10);
    if(step<=1e-10||value-f<2e-17) break;
    const s=vs[ptr],v=vy[ptr];
    for(let i=0;i<m;i++) {s[i]=y[i]-x[i];v[i]=w[i]-g[i];}
    const sv=dot(s,v);
    if(sv>1e-22) {
      gamma=sv/dot(v,v);
      rho[ptr]=1/sv;ptr=(ptr+1)%H;len=Math.min(H,len+1);
    } else len=0;
    value=f;
    [x,y]=[y,x];[g,w]=[w,g];
  }
  return x;
}
export function continuation(x,schedule) {
  for(let [b,i] of schedule) x=normalize(minimize(x,b,i));
  return x;
}

function insertion(name,j) {
  const a=seed(name);
  if(j===0) a.push(Array(5).fill(-1/Math.sqrt(5)));
  else {
    const samples=[1,24,256][j%3];
    let h=Infinity,best;
    for(let i=0;i<samples;i++) {
      const x=rnd5(),m=Math.max(...a.map(y=>dot(x,y)));
      if(m<h) {h=m;best=x;}
    }
    a.push(best);
    for(const v of a) axpy(v,rnd5(),[.001,.04,.12,.23,.35,.49,.72][j%7]);
  }
  return normalize(Float64Array.from(a.flat()));
}
export const short=[[0,180],[70,110],[300,140],[1500,200],[9000,260]];
export const polish=[[20000,450],[100000,650],[500000,900],[3000000,1100],[20000000,1300],[1e8,1800],[1e9,2000]];
export function record(x) {
  const {max,over}=summary(x);
  return {max,over,rows:rows(x)};
}
export function save(name,data) {
  fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify(data,null,2)+'\n');
}
if(path.resolve(process.argv[1])===source) {
  const n=Number(process.argv[2]??64);
  const rankings=[];
  for(let name of 'DLQR') {
    let log=[];
    for(let trial=0;trial<n;trial++) {
      const x=insertion(name,trial);
      const sched=(trial%4===3)?[[21,150],...short.slice(1)]:short;
      const y=continuation(x,sched);
      log.push({...record(y),trial});
    }
    log.sort((a,b)=>a.max-b.max);
    const unique=log.filter((v,i)=>!i||v.max-log[i-1].max>1e-7);
    const final=unique.slice(0,4).map(({rows,trial})=>({
      ...record(continuation(Float64Array.from(rows.flat()),polish)),trial
    })).sort((a,b)=>a.max-b.max);
    console.log(name,n,final.map(r=>r.max));
    rankings.push({name,starts:n,raw:log.map(({max,trial})=>[trial,max]),final});
  }
  save('insertions',rankings);
}
