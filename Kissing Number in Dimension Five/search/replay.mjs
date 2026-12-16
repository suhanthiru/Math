// Independent replay of the overlap bound. No numerical optimizer is used.
import assert from 'node:assert/strict';
const bit=i=>1n<<BigInt(i);
const prod=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
function sqrt(x) {
  let lo=0n,hi=x+1n;
  while(hi-lo>1) {
    const m=(lo+hi)>>1n;
    if(m*m<=x) lo=m;
    else hi=m;
  }
  return lo;
}
function shared4(s) {for(let i=0;i<3;i++) s&=s-1n;return s!==0n;}
function radius(x,b) {return prod(x,x)-200n*b*b;}
function clip(V,w,c,id) {
  const plus=[],minus=[],out=[];
  for(const v of V) {
    const s=prod(w,v.x)-c*v.b;
    if(s>0n) plus.push([v,s]);
    else if(s<0n) {minus.push([v,-s]);out.push(v);}
    else out.push({...v,active:v.active|id});
  }
  for(const [p,s] of plus) for(const [q,t] of minus) {
    const common=p.active&q.active;
    if(!shared4(common)) continue;
    const x=p.x.map((v,i)=>v*t+q.x[i]*s),b=p.b*t+q.b*s;
    out.push({x,b,active:common|id});
  }
  return out;
}
function check(A,V,W,k) {
  const w=A[0].map((_,j)=>A.reduce((s,y,i)=>s+((bit(i)&W)?10000n*y[j]:0n),0n));
  const t=BigInt(k+2)*100n*prod(w,w);
  const c=1n+sqrt(t/BigInt(k+1));
  assert(t>0n&&c*c*BigInt(k+1)>t);
  const out=clip(V,w,c,bit(42));
  return out.every(({x,b})=>{
    const r=radius(x,b);
    return r<0n||(r===0n&&A.some(p=>p.every((v,j)=>v*b===x[j])));
  });
}

export function replay(arr,points) {
  const A=arr.map(x=>x.map(BigInt));
  const classes=new Map(),exceptional=new Map();
  for(const {key,bad} of points) {
    const x=key.split(',').map(BigInt), b=x.pop();
    for(let j=0;j<5;j++) x[j]*=100n;
    const active=A.reduce((s,y,i)=>s|(prod(x,y)===100n*b?bit(i):0n),0n);
    const B=bad.reduce((s,i)=>s|bit(i),0n);
    if(!classes.has(B)) classes.set(B,[]);
    classes.get(B).push({x,b,active});
    if(radius(x,b)<0n) continue;
    if(bad.length<=2) {
      assert(bad.length===1&&A[bad[0]].every((v,j)=>x[j]===b*v));
    } else exceptional.set(B,bad.length);
  }
  const possible=new Map();
  function include(B,D) {
    if(!possible.has(B)) possible.set(B,new Set());
    possible.get(B).add(D);
  }
  for(const [D,length] of exceptional) {
    include(D,D);
    if(length===3) for(let i=0;i<40;i++) include(D|bit(i),D);
  }
  const counts={one3:0,one4:0,three4:0};
  for(const [B,masks] of possible) {
    const V=[];
    for(let s=B;;s=(s-1n)&B) {
      for(const v of classes.get(s)??[]) V.push({...v,active:v.active&~B});
      if(!s) break;
    }
    const k=exceptional.get(B)===3?3:4;
    const W=[...masks].reduce((s,t)=>s|t,0n);
    if(check(A,V,W,k)) {counts['one'+k]++;continue;}
    const T=[...masks].filter(t=>exceptional.get(t)===3);
    assert(k===4&&T.length===2&&174**2>150*200);
    let U=V,step=40;
    for(let i=0;i<40;i++) if(bit(i)&(T[0]^T[1])) U=clip(U,A[i],174n,bit(step++));
    assert(step===42&&check(A,U,masks.size===2?W:T[0]&T[1],2));
    counts.three4++;
  }
  return counts;
}
