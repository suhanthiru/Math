import {replay} from './replay.mjs';
import {integerSeed, dot, save} from './run.mjs';
import assert from 'node:assert/strict';

function three(a,b,c,i,j,k) {
  return a[i]*(b[j]*c[k]-b[k]*c[j]) + a[j]*(b[k]*c[i]-b[i]*c[k]) + a[k]*(b[i]*c[j]-b[j]*c[i]);
}
function four(a,b,c,d,i,j,k,l) {
  return a[i]*three(b,c,d,j,k,l)-a[j]*three(b,c,d,i,k,l)+a[k]*three(b,c,d,i,j,l)-a[l]*three(b,c,d,i,j,k);
}
function solve(p,q,r,s,t) {
  // Find the normal to four differences by cofactor expansion.
  const a=q.map((x,i)=>x-p[i]),b=r.map((x,i)=>x-p[i]);
  const c=s.map((x,i)=>x-p[i]),d=t.map((x,i)=>x-p[i]);
  const u=[four(a,b,c,d,1,2,3,4), -four(a,b,c,d,0,2,3,4),
    four(a,b,c,d,0,1,3,4), -four(a,b,c,d,0,1,2,4), four(a,b,c,d,0,1,2,3)];
  let h=dot(u,p);
  if(!h) return null;
  if(h<0) {h=-h;for(let i=0;i<5;i++) u[i]=-u[i];}
  return {h,u};
}
function gcd(a,b) {return b?gcd(b,a%b):a;}

function enumerate(name) {
  // Exact integer coordinates at squared radius 200.
  const a=integerSeed(name);
  for(const [i,x] of a.entries()) {
    assert.equal(dot(x,x),200);
    for(let j=0;j<i;j++) assert(dot(x,a[j])<=100);
  }
  for(let i=0;i<5;i++) {
    assert.equal(a.reduce((s,x)=>s+x[i],0),0);
    for(let j=0;j<5;j++) assert.equal(a.reduce((s,x)=>s+x[i]*x[j],0),i===j?1600:0);
  }
  const book=Array.from({length:5},()=>({nonsingular:0,peak:0,peakFraction:[],exceptional:new Set()}));
  const points=new Map();
  let tested=0,singular=0;
  for(let i=0;i<40;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++)
   for(let l=0;l<k;l++) for(let m=0;m<l;m++) {
    tested++;
    const point=solve(a[i],a[j],a[k],a[l],a[m]);
    if(!point) {singular++;continue;}
    const {u,h}=point;
    const bad=[];
    for(let n=0;n<40;n++) {
      if(dot(u,a[n])>h) bad.push(n);
      if(bad.length>=book.length) break;
    }
    const b=book[bad.length]; if(!b) continue;
    b.nonsingular++;
    const S=50*dot(u,u),T=h*h;
    assert(Number.isSafeInteger(S)&&Number.isSafeInteger(T));
    if(!b.peakFraction.length || BigInt(S)*BigInt(b.peakFraction[1])>BigInt(T)*BigInt(b.peakFraction[0])) {
      const g=gcd(S,T);
      b.peak=S/T;
      b.peakFraction=[S/g,T/g];
    }
    const g=u.reduce((x,y)=>gcd(x,Math.abs(y)),h);
    const key=[...u,h].map(x=>x/g).join(',');
    points.set(key,{key,bad});
    if(S>=T && !a.some(x=>x.every((v,j)=>100*u[j]===v*h))) b.exceptional.add(key);
  }
  assert.equal(tested,658008);
  assert.deepEqual(book[0].peakFraction,[5,8]);
  const covered=replay(a,points.values());
  return {name,tested,singular,covered,book:book.map(({exceptional,...b})=>({...b,exceptional:exceptional.size}))};
}
const results=[];
for(let n of 'DLQR') {
  let r=enumerate(n);
  console.log(n,r.singular,r.covered);
  results.push(r);
}
save('vertices',results);
