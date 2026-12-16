'use strict';
// Node.js 20+, standard library only. Bits 0,1,2 are row 0 of a 3x3 matrix.
const assert = require('node:assert/strict');
const range = n => Array.from({length:n},(_,i)=>i);
function rank(rows) {
  const pivots = [];
  let count=0;
  for (let x of rows) {
    while (x) {
      const i = 31 - Math.clz32(x);
      if (!pivots[i]) {pivots[i]=x; count++; break;}
      x ^= pivots[i];
    }
  }
  return count;
}
const rows = x => [x&7,(x>>3)&7,x>>6];
const rk = range(512).map(x=>rank(rows(x)));
const trans = x => (x&273) | ((x&34)<<2) | ((x&136)>>2) | ((x&4)<<4) | ((x&64)>>4);
function generators() {
  // Left and right multiplication by a transposition, a 3-cycle and a shear.
  const rowMoves = [x=> ((x&7)<<3) | ((x&56)>>3) | (x&448),
    x=> ((x&63)<<3) | (x>>6), x=> x^((x&7)<<3)];
  return [trans,...rowMoves,...rowMoves.map(g=>x=>trans(g(trans(x))))].map(g=>range(512).map(g));
}
function lines() {
  const generate=generators(), covered=new Set(), reps=[];
  const key=(a,b)=>512*Math.min(a,b,a^b)+Math.max(a,b,a^b);
  for (let a=1; a<512; a++) for (let b=a+1; b<512; b++) {
    if (covered.has(key(a,b))) continue;
    let orbit=[key(a,b)];
    covered.add(orbit[0]);
    for (let q=0;q<orbit.length;q++) for (const g of generate) {
      const p=key(g[orbit[q]>>9],g[orbit[q]&511]);
      if (!covered.has(p)) {covered.add(p); orbit.push(p);}
    }
    const triple=[a,b,a^b].sort((u,v)=>rk[v]-rk[u] || u-v);
    reps.push({triple,ranks:triple.map(x=>rk[x]),size:orbit.length});
  }
  assert.equal(covered.size,511*510/6);
  assert.equal(reps.length,14);
  return reps;
}
function blockBound(a,b) {
  let best=10, x=0;
  for (let y=0; y<512; y++) {
    const cost = rk[y]+rk[y^a]+rk[y^b];
    if (cost<best) {x=y; best=cost;}
  }
  return {upper:3*best,x};
}

const xor = (a,b) => a.map((x,i)=>x^b[i]);
const eye = n=>range(n).map(i=>1<<i);
function product(a,b) {
  return a.map(x=>b.reduce((sum,y,i)=>sum ^ ((x>>i)&1 ? y : 0),0));
}
function inverse(a) {
  const n=a.length, aug=a.map((x,i)=>x | (1<<(n+i)));
  for (let i=0; i<n; i++) {
    const pivot=aug.findIndex((x,j)=>j>=i && (x>>i)&1);
    assert(pivot>=0);
    [aug[i],aug[pivot]]=[aug[pivot],aug[i]];
    for (let j=0; j<n; j++) if (j!==i && ((aug[j]>>i)&1)) aug[j]^=aug[i];
  }
  const result=aug.map(x=>x>>n);
  assert.deepEqual(product(result,a),eye(n));
  return result;
}
const lift=x=>[0,3,6].flatMap(i=>rows(x).map(y=>y<<i));
function lower(M,N) {
  let bound=Math.ceil((rank(M)+rank(N)+rank(xor(M,N)))/2);
  const bounds={triangle:bound, rowSpan:rank([...M,...N]),
    colSpan:rank(M.map((x,i)=> x|(N[i]<<9)))};
  // Compress both slices to the same active rows and columns.
  const keep=M.map((x,i)=>!!(x|N[i]));
  const used=[...M,...N].reduce((x,y)=>x|y);
  const columns=range(9).filter(i=>used>>i&1);
  const reduce=A=>A.filter((x,i)=>keep[i]).map(x=>
      columns.reduce((v,j,k)=>v|((x>>j&1)<<k),0));
  const A=reduce(M), B=reduce(N);
  const n=A.length;
  if (n===columns.length && rank(A)===n) {
    const K=product(inverse(A),B);
    for (const [i,L] of [K,xor(K,eye(n))].entries()) {
      bounds['projection'+i]=n+rank(L)-rank(product(L,L));
    }
  }
  // Restrict to a coordinate subspace J of the domain. Project away
  // independent output vectors modulo the images of the restriction.
  for (let J=1; J<511; J++) {
    const U=M.map(x=>x&J), V=N.map(x=>x&J);
    const output=rank(U.map((x,i)=>x|(V[i]<<9)));
    const input=rank([...U,...V]);
    const val=bounds.colSpan-output+input;
    if (val>Math.max(...Object.values(bounds))) {
      bounds.substitution=val;
    }
  }
  return bounds;
}
function witness14(M,N) {
  const K=product(inverse(M),N);
  // Z with four columns such that [KZ,(I+K)Z] has rank eight.
  let state=1;
  for(let attempt=0; attempt<1000; attempt++) {
    const Z=range(9).map(()=>{state=(Math.imul(1664525,state)+1013904223)>>>0; return state>>>28;});
    const U=product(K,Z), V=xor(Z,U), W=U.map((x,i)=>x|(V[i]<<4));
    if (rank(W)<8) continue;
    for (let k=0;k<9;k++) {
      const S=W.map((x,i)=>i===k? x|256 : x);
      if (rank(S)<9) continue;
      const P=product(U,inverse(S));
      assert.deepEqual(product(P,P),P);
      assert.deepEqual(product(P,Z),U);
      return product(M,P);
    }
  }
  throw Error('No successful projection');
}
function solve(rep) {
  const [a,b]=rep.triple;
  const M=lift(a), N=lift(b);
  const bounds=lower(M,N), lb=Math.max(...Object.values(bounds));
  let X=lift(blockBound(a,b).x);
  const cost=Y=>[rank(Y),rank(xor(M,Y)),rank(xor(N,Y))];
  const sum=ns=>ns.reduce((x,y)=>x+y);
  if (lb===14 && sum(cost(X))>14) X=witness14(M,N);
  assert.equal(sum(cost(X)),lb);
  return {...rep,bounds,X,costs:cost(X),value:lb};
}
const output=lines().map(solve);
assert.deepEqual(output.map(o=>o.value).sort((a,b)=>a-b),[6,6,9,9,9,9,9,9,12,12,12,12,12,14]);
console.log('[\n'+output.map(o=>'  '+JSON.stringify(o)).join(',\n')+'\n]');
