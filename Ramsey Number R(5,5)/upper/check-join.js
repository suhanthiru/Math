'use strict';
// Independent join. Fix a representative ordering on L, generate its
// entire automorphism group, and use a trie to query all degree budgets.
process.chdir(__dirname);
const fs=require("node:fs"), assert=require("node:assert/strict");
const lines=n=>fs.readFileSync(n,"ascii").trimEnd().split(/\r?\n/);
const db=lines("r45_24.g6");
const entries=new Map(lines('shapes.csv').slice(1).map(s=>[s.split(',')[0],new Set()]));
for(let file of ['subsets.csv','partners.csv'])for(let line of lines(file).slice(1)){
 const [id,e,h,name]=line.split(',');entries.get(name).add(id+':'+h);
}
const X=[0,1,2,3,4,5,6];
const pc=new Uint8Array(1<<24);
for(let i=1;i<pc.length;i++)pc[i]=pc[i>>1]+(i&1);
function unpack(spec){
 const [id,h]=spec.split(':'), mask=parseInt(h,16);
 const blue=new Int32Array(24);
 let y=1,x=0;
 for(let ch of db[id].slice(1))for(let b=32;b;b>>=1){
  if((ch.charCodeAt(0)-63)&b){blue[x]|=1<<y;blue[y]|=1<<x;}
  if(++x===y){++y;x=0;}
 }
 const L=blue.reduce((a,b,i)=>{if(mask>>i&1)a.push(i);return a},[]);
 const red=blue.map((v,i)=>v^0xffffff^(1<<i));
 const adj=L.map(i=>L.map(j=>red[i]>>j&1));
 const def=L.map(i=>8-pc[blue[i]&~mask]);
 const pair=L.map(i=>L.map(j=>{
  const links=red[i]>>j&1?red:blue;
  return pc[links[i]&links[j]&~mask];
 }));
 return {adj,def,pair};
}
function eachPermutation(p,rest,f){
 if(!rest.length)f(p);
 for(let i of rest)eachPermutation(p.concat(i),rest.filter(j=>j!==i),f);
}
const checks=require('./join.json');assert.equal(checks.length,entries.size);
let excluded=0;
for(let [id,[name,specs]] of Array.from(entries).entries()){
 const result=checks[id];assert.equal(result.type,id+1);assert.equal(result.red,name);assert.equal(result.copies,specs.size);
 const M=name.split('/').map(s=>[...s].map(Number));
 const deg=R=>R.map(row=>6-row.reduce((a,b)=>a+b));
 const budget=R=>R.map((row,i)=>row.map((c,j)=>{
  let cap=13-(c===0?2:0);
  for(let k of X)if(i!==k&&j!==k&&R[i][k]===c&&R[j][k]===c)--cap;
  return cap;
 }));
 if(result.witness){
  const [a,ah,b,bh,p]=result.witness;
  assert.deepEqual(p.slice().sort(),X);
  assert(specs.has(a+':'+ah)&&specs.has(b+':'+bh));
  const A=unpack(a+':'+ah),B=unpack(b+':'+bh);
  for(let i of X){
   assert(A.def[i]+B.def[p[i]]<=deg(A.adj)[i]);
   for(let j=0;j<i;j++){
    assert.equal(A.adj[i][j],B.adj[p[i]][p[j]]);
    assert(A.pair[i][j]+B.pair[p[i]][p[j]]<=budget(A.adj)[i][j]);
   }
  }
  continue;
 }
 const map=new Map(),aut=[];
 eachPermutation([],X,p=>{
  const code=p.map(i=>p.map(j=>M[i][j]).join('')).join('/');
  const inverse=X.map(i=>p.indexOf(i));
  map.set(code,inverse);
  if(code===name)aut.push(p);
 });
 const trie=new Map(),buckets=[];
 for(let spec of specs){
  const {adj,def,pair}=unpack(spec);
  const p=map.get(adj.map(s=>s.join('')).join('/'));assert(p);
  const d=p.map(i=>def[i]);
  let cur=trie;
  for(let f of d){
   if(!cur.has(f))cur.set(f,new Map());
   cur=cur.get(f);
  }
  if(!cur.list){cur.list=[];buckets.push({d,rows:cur.list});}
  cur.list.push(p.map(i=>p.map(j=>pair[i][j])));
 }
 const lim=deg(M), cap=budget(M);
 for(let {d,rows} of buckets)for(let p of aut){
  function seek(node,i){
   if(i<7){
    for(let [s,child] of node)if(s+d[p[i]]<=lim[i])seek(child,i+1);
    return;
   }
   for(let A of rows)outer:for(let B of node.list){
    for(let j of X)for(let k=0;k<j;k++)
     if(A[p[j]][p[k]]+B[j][k]>cap[j][k])continue outer;
    throw Error('Unexpected compatible pair, type '+(id+1));
   }
  }
  seek(trie,0);
 }
 console.log('Excluded type',id+1,'using',aut.length,'automorphisms');excluded++;
}
console.log('Independently checked',excluded,'exclusions and',checks.length-excluded,'surviving witnesses.');
