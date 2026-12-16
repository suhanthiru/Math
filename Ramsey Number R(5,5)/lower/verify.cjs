// Independent checker for the four-free-length proof. Node.js, no packages.
// It reconstructs the whole partition and checks unit-conflict trees.
'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');
const n=43, ALL=(1<<21)-1;
function bit(a,b){
  const d=Math.abs(a-b);
  return 1<<(Math.min(d,n-d)-1);
}
function popcnt(x){
  let t=0;
  while(x){ t++; x &= x-1; }
  return t;
}
const any = new Uint8Array(ALL+1);
const once = new Uint32Array(ALL+1), twice = new Uint32Array(ALL+1);
const orbits=[], support=[];
// A translate has an edge from 0 to some j and its five points sum
// to zero in exactly one translate. Center each five-set directly.
const seen = new Set();
for(let j=1;j<40;++j)for(let k=j+1;k<41;++k)
for(let l=k+1;l<42;++l)for(let m=l+1;m<43;++m){
  const s=[0,j,k,l,m];
  let mask=0;
  for(let a=1;a<5;a++)for(let b=0;b<a;b++)mask|=bit(s[a],s[b]);
  any[mask]=1;
  let offset=0;
  while((j+k+l+m+5*offset)%43)offset++;
  const w=s.map(z=>(z+offset)%43).sort((a,b)=>a-b);
  const key=w.reduce((x,y)=>x*43+y,0);
  if(!seen.has(key)){
    seen.add(key);
    orbits.push(w); support.push(mask);
  }
}
assert.equal(orbits.length,22386);
// For each oriented canonical edge {0,d}, enumerate all potential
// five-sets having this as the only edge of its length. The other
// nine lengths are allowed to repeat.
for(let d=1;d<=21;d++)for(let i=1;i<41;i++)if(i!==d)
for(let j=i+1;j<42;j++)if(j!==d)for(let k=j+1;k<43;k++)if(k!==d){
  const e=bit(0,d);
  const q=bit(0,i)|bit(0,j)|bit(0,k)|bit(d,i)|bit(d,j)|bit(d,k)
          |bit(i,j)|bit(j,k)|bit(k,i);
  if(!(q&e)){
    twice[q]|=once[q]&e;
    once[q]|=e;
  }
}
// Down-set union, retaining the distinction one / at least two.
for(let step=1;step<=ALL;step*=2)for(let j=0;j<=ALL;j+=step*2){
  for(let a=j;a<j+step;a++){
    const b=a+step;
    any[b]|=any[a];
    twice[b]|=twice[a]|(once[a]&once[b]);
    once[b]|=once[a];
  }
}
function isFirst(f){
  for(let a=1;a<43;a++){
    let image=0;
    for(let d=1;d<=21;d++)if(f&(1<<(d-1)))image|=bit(0,a*d%43);
    if(image<f)return false;
  }
  return true;
}
const lines=fs.readFileSync('trees.txt','utf8').trim().split(/\r?\n/);
let lineNo=0;
function replay(f,r,b){
  const line=lines[lineNo++];
  assert.match(line,/^\d+ \d+ \d+ (?:[0-9a-f]{2})+$/);
  const [mask,red,code,hex]=line.split(' ');
  assert.equal(+mask,f);assert.equal(+red,r);
  const limit=+code%100, mode=Math.floor(+code/100);
  assert.ok([2,3,10].includes(limit)&&mode===0);
  const words=Buffer.from(hex,'hex');
  let pos=0;
  const size=popcnt(f)*43;
  // 0 unknown, 1 red, 2 blue. Each constraint lists a colour to
  // avoid and all its free variables, then -1. Omit centroid 0.
  const cs=[];
  for(let z=0;z<orbits.length;z++){
    const t=support[z];
    if((r&t)&&(b&t))continue;
    const pts=orbits[z], colour=(t&r)?1:2;
    if(popcnt(t&f)>limit)continue;
    const starts=[],base=[];
    for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
      const e=bit(pts[i],pts[j]);
      if(f&e){
        starts.push((pts[j]-pts[i])<=21?pts[i]:pts[j]);
        base.push(popcnt((e-1)&f)*43);
      }
    }
    assert.ok(starts.length>0);
    if(starts.length>limit)continue;
    for(let u=0;u<43;u++){
      if((u+mode*t)%43===0)continue;
      if(!(t&(r|b))){
        cs.push(3-colour);
        for(let j=0;j<starts.length;j++)cs.push(base[j]+(u+starts[j])%43);
        cs.push(-1);
      }
      cs.push(colour);
      for(let j=0;j<starts.length;j++)cs.push(base[j]+(u+starts[j])%43);
      cs.push(-1);
    }
  }
  function conflict(values){
    let changed=true;
    while(changed){
      changed=false;
      for(let i=0;i<cs.length;){
        const bad=cs[i++];
        let left=0,v=-1;
        for(;cs[i]>=0;i++){
          const x=values[cs[i]];
          if(x===0){left++;v=cs[i];}
          else if(x!==bad)left+=2;
        }
        ++i;
        if(!left)return true;
        if(left===1){values[v]=3-bad;changed=true;}
      }
    }
    return false;
  }
  // Short preorder binary trees. Force antecedents from scratch at
  // every leaf by repeated full scans, independently of the solver.
  function node(values){
    assert.ok(pos<words.length);
    const test=words[pos++];
    if(test===255){
      assert.ok(conflict(values),'unproved leaf at tree '+lineNo);
      return;
    }
    assert.ok(test<size&&values[test]===0);
    const child=values.slice(); child[test]=2; node(child);
    values[test]=1; node(values);
  }
  node(new Uint8Array(size));assert.equal(pos,words.length);
  return words.length;
}
for(let k=0;k<=4;k++){
  let nf=0,all=0,pass=0,trees=0,nodes=0;
  for(let f=0;f<=ALL;f++){
    if(popcnt(f)!==k||!isFirst(f))continue;
    nf++;
    const fixed=ALL^f;
    // Highest fixed length is red. Iterate the blue masks in ascending order.
    for(let b=0;b*2<fixed;b=(b-fixed)&fixed){
      const r=fixed^b; all++;
      if(any[r]||any[b])continue;
      pass++;
      if(f&(twice[r]|twice[b]))continue;
      nodes+=replay(f,r,b);trees++;
    }
  }
  console.log({k,nf,all,pass,trees,nodes});
}
assert.equal(lineNo,lines.length);
console.log('Verified '+lineNo+' trees; at least two defects for all stated templates.');
// Direct, all-subset check of the separately generated tabu output.
const g=fs.readFileSync('tabu_best.txt','utf8').trim().split(/\r?\n/);
assert.equal(g.length,n);
for(let i=0;i<n;i++){
  assert.match(g[i],/^[01]{43}$/);assert.equal(g[i][i],'0');
  for(let j=0;j<i;j++)assert.equal(g[i][j],g[j][i]);
}
let count=[0,0],total=0;
for(let a=0;a<39;a++)for(let b=a+1;b<40;b++)
for(let c=b+1;c<41;c++)for(let d=c+1;d<42;d++)for(let e=d+1;e<43;e++){
  total++;
  const x=g[a][b];
  if(g[a][c]===x&&g[a][d]===x&&g[a][e]===x&&g[b][c]===x&&g[b][d]===x
   &&g[b][e]===x&&g[c][d]===x&&g[c][e]===x&&g[d][e]===x)count[+x]++;
}
assert.equal(total,962598);assert.equal(count[0]+count[1],107);
console.log({total,blue:count[0],red:count[1]});



