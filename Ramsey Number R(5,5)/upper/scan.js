'use strict';
const assert = require("node:assert/strict");
const fs = require("node:fs"), crypto = require("node:crypto");
process.chdir(__dirname);
assert.equal(crypto.createHash("sha256").update(fs.readFileSync("r45_24.g6")).digest("hex"),
  "83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0");
const rows=fs.readFileSync('r45_24.g6','ascii').trim().split(/\r?\n/);
const pc = new Uint8Array(65536); for(let i=1;i<pc.length;++i)pc[i]=1+pc[i&(i-1)];
function pop(i){return pc[i&65535]+pc[i>>16]}
function ix(i){return 31-Math.clz32(i & -i)}
const blue=new Int32Array(24),red=new Int32Array(24);
function load(row){
 blue.fill(0);
 let p=0;
 for (let j=1;j<24;++j) for(let i=0;i<j;++i,++p) if((row.charCodeAt(1+Math.trunc(p/6))-63)&(32>>(p%6))){blue[i]|=1<<j;blue[j]|=1<<i}
 for(let i=0;i<24;++i)red[i]=0xffffff^(1<<i)^blue[i]
}
function clique3(S){
 while(S){
  let a=ix(S);S&=S-1;
  let T=red[a]&S;
  while(T){
   let b=ix(T); T&=T-1;
   if(red[b]&T)return true;
  }
 }
 return false;
}
function clique4(S){
 while(S){
  let a=ix(S);S&=S-1;
  if(clique3(red[a]&S))return true;
 }
 return false;
}
// Find all 17-subsets without red K4. Blue K4 is absent in a catalogue graph.
// Root on the smallest label, with eight red and eight blue neighbours.
// Add red neighbours first, then blue. Reject as soon as a red K4 appears.
function extend(S,F,k,second){
 if(!k){
  if(second) extend(S,second,8,0);
  else hits.push(S^0xffffff);
  return;
 }
 while(pop(F)>=k){
  const a=ix(F); F&=F-1;
  if(!clique3(red[a]&S))extend(S|(1<<a),F,k-1,second);
 }
}
let hits;
function list(){
 let avail=0xffffff;
 hits=[];
 while(pop(avail)>=17){
  const a=ix(avail); avail&=avail-1;
  const R=red[a]&avail,B=blue[a]&avail;
  if(pop(R)>=8&&pop(B)>=8)extend(1<<a,R,8,B);
 }
 return hits.sort((a,b)=>a-b);
}
// Canonical red adjacency matrix, with rows ordered by nondecreasing degree.
const CAN=new Map();
function signature(a){
 const key=a.join(',');
 if(CAN.has(key))return CAN.get(key);
 const deg=a.map(pop);
 let best='x';
 function rec(p,used){
  let id=p.length;
  if(id===7){
   const mask=p.map(i=>p.map(j=>a[i]>>j&1).join('')).join('/');
   if(mask<best)best=mask;return;
  }
  let d=8;for(let i=0;i<7;i++)if(!(used>>i&1))d=Math.min(d,deg[i]);
  for(let i=0;i<7;i++)if(!(used>>i&1)&&deg[i]===d){p.push(i);rec(p,used|(1<<i));p.pop()}
 }
 rec([],0);CAN.set(key,best);return best;
}
assert.equal(rows.length,352366);
const hist={},stats={},sparse=[],records=['index0,e,L_hex,canonical_red_rows'];
for(let i=0;i<rows.length;++i){
 assert.match(rows[i],/^W[?-~]{46}$/);
 load(rows[i]);
 const e=blue.reduce((a,v)=>a+pop(v),0)/2;

 const tally=e>=124?(stats[e]??=[0,0,0]):[0,0,0];
 ++tally[0];
 const sets=list(); if(sets.length)++tally[1]; tally[2]+=sets.length;
 for(const L of sets){
  assert.equal(pop(L),7);
  assert(!clique4(0xffffff^L));
  const p=[];
  for(let S=L;S;S&=S-1)p.push(ix(S));
  const redL=p.map(a=>p.reduce((f,b,j)=>f|((red[a]>>b&1)<<j),0));
  const k=signature(redL);
  if(e<124){sparse.push([i,e,L.toString(16).padStart(6,"0"),k]);continue;}
  (hist[k]??={})[e]=(hist[k][e]||0)+1;
  records.push([i,e,L.toString(16).padStart(6,'0'),k].join(','));
 }
}
const shapes=Object.entries(hist).sort(([a],[b])=>a<b?-1:a>b?1:0);
const table=['red_rows,e124,e125,e126,e127,e128,e129',...shapes.map(([a,h])=>[a,...[124,125,126,127,128,129].map(k=>h[k]||0)].join(','))];
const report=JSON.stringify({stats,shapesAtLeast:Object.fromEntries([124,125,126,127,128,129].map(e=>[e,shapes.filter(([a,h])=>Object.keys(h).some(k=>Number(k)>=e)).length]))},null,2);
function writeOrCompare(file,s){
 if(process.argv[2]==='--generate')fs.writeFileSync(file,s);
 else assert.equal(fs.readFileSync(file,"ascii")===s,true,file+' mismatch');
}
writeOrCompare('subsets.csv',records.join('\n')+'\n');
writeOrCompare('shapes.csv',table.join('\n')+'\n');
writeOrCompare('summary.json',report+'\n');
const partners=sparse.filter(row=>Object.hasOwn(hist,row[3])).map(row=>row.join(','));
writeOrCompare('partners.csv',[records[0],...partners].join('\n')+'\n');
console.log(report,partners.length,'lower-density partners');


