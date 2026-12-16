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

function mul(a,b) {
  const c=rows(b);
  return rows(a).reduceRight((value,y)=>8*value+
      ((y&1?c[0]:0)^(y&2?c[1]:0)^(y&4?c[2]:0)),0);
}
function makeGroup() {
  const G=[], all=range(512), GL=all.filter(x=>rk[x]===3);
  assert.equal(GL.length,168);
  const left=GL.map(p=>all.map(x=>mul(p,x)));
  const right=GL.map(q=>all.map(x=>mul(x,q)));
  for (const one of left) for (const two of right) {
    const f=new Uint16Array(512), g=new Uint16Array(512);
    for(let i=0;i<512;i++) {
      f[i]=one[two[i]];
      g[trans(i)]=f[i];
    }
    G.push(f,g);
  }
  assert.equal(G.length,56448);
  // Check distinct actions on the nine matrix units.
  const keys=G.map(g=>range(9).map(i=>g[1<<i]).join(','));
  assert.equal(new Set(keys).size,G.length);
  return G;
}
// Canonical key for the span of up to four 9-bit vectors. A dependent
// tuple has key zero. The encoding needs at most 36 bits, held in Number.
const scratch=new Uint16Array(4);
function key(a,b,c,d,n) {
  scratch[0]=a; scratch[1]=b; scratch[2]=c; scratch[3]=d;
  let out=0;
  for (let i=0;i<n;i++) {
    let k=i;
    for(let j=i+1;j<n;j++) if(scratch[j]>scratch[k]) k=j;
    const x=scratch[k];
    if(!x) return 0;
    const pivot=1<<(31-Math.clz32(x));
    scratch[k]=scratch[i];
    scratch[i]=x;
    for (let j=0;j<n;j++) if(i!==j && (scratch[j]&pivot)) scratch[j]^=x;
  }
  for(let i=0;i<n;i++) out=out*512+scratch[i];
  return out;
}
function decode(x) {
  const basis=[];
  while(x>0) {basis.unshift(x&511); x=Math.floor(x/512);}
  return basis;
}
const G=makeGroup();
function extend(reps,n) {
  const candidates=new Set();
  // Every n-space has a hyperplane, and a translate of that hyperplane
  // belongs to reps. Add every possible extra vector to each such rep.
  for(const {basis:[a=0,b=0,c=0]} of reps) {
    for(let x=1;x<512;x++) {
      const y=key(x,a,b,c,n);
      if(y) candidates.add(y);
    }
  }
  const result=[];
  for(const id of candidates) {
    const basis=decode(id), [a=0,b=0,c=0,d=0]=basis;
    let stabilizer=0;
    for(const g of G) {
      const y=key(g[a],g[b],g[c],g[d],n);
      if(y===id) stabilizer++;
      candidates.delete(y);
    }
    const size=G.length/stabilizer;
    assert(Number.isInteger(size));
    result.push({basis,size});
  }
  return result;
}
function orthogonal({basis,size}) {
  const perp=[];
  for(let x=1;x<512;x++) {
    const dot=y=>{let z=x&y; z^=z>>8; z^=z>>4; z^=z>>2; return (z^(z>>1))&1;};
    if (basis.every(y=>!dot(y)) && rank([...perp,x])>perp.length) perp.push(x);
  }
  assert.equal(perp.length+basis.length,9);
  return {basis:perp,size};
}
const orbits=[[{basis:[],size:1}]];
for(let n=1;n<=4;n++) orbits.push(extend(orbits[n-1],n));
for(let n=5;n<=9;n++) orbits.push(orbits[9-n].map(orthogonal));
const counts=orbits.map(reps=>reps.length);
assert.deepEqual(counts,[1,3,14,68,162,162,68,14,3,1]);
let total=0, expected=1;
for(let n=0;n<=9;n++) {
  const count=orbits[n].reduce((v,o)=>v+o.size,0);
  assert.equal(count,expected); // Gaussian binomial coefficient [9 choose n]_2
  total+=count;
  expected=expected*((1<<(9-n))-1)/((1<<(n+1))-1);
}
assert.equal(total,8283458);
console.log('[\n'+orbits.map(reps=>'  [\n'+reps.map(rep=>'    '+JSON.stringify(rep)).join(',\n')+'\n  ]').join(',\n')+'\n]');
