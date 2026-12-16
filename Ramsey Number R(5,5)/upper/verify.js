'use strict';
// A second traversal. Separate graph6 decoding, no early red K4 pruning,
// largest pivot first. Verify every shape by its full orbit under S_7.
process.chdir(__dirname);
const assert = require("node:assert/strict");
const read = name => require("node:fs").readFileSync(name,"ascii").trimEnd().split(/\r?\n/);
const db = read("r45_24.g6");
assert.equal(db.length,352366);
const answer = read("subsets.csv");
let row=1,partnerRow=1; const partners=read("partners.csv");
const report = require("./summary.json");
const shapes = read("shapes.csv").slice(1);
const orbit=new Map(),tally={},expected={};
function permute(p,available,f) {
 if(!available.length) return f(p);
 for(let x of available)permute(p.concat(x),available.filter(y=>x!==y),f);
}
for(let line of shapes){
 const [name,...counts]=line.split(',');
 expected[name]=counts.map(Number);
 tally[name]=Array(6).fill(0);
 const A=name.split('/');
 const degrees=A.map(s=>s.replaceAll('0','').length);
 permute([],[0,1,2,3,4,5,6],p=>{
  const code=p.map(i=>p.map(j=>A[i][j]).join('')).join('/');
  if(p.every((a,k)=>!k || degrees[p[k-1]]<=degrees[a]))assert(name<=code);
  if(orbit.has(code))assert.equal(orbit.get(code),name);
  orbit.set(code,name);
 });
}
const n=24;
const red=Array.from({length:n},()=>new Uint8Array(n));
const pop=new Uint8Array(1<<n);
for(let i=1;i<pop.length;++i)pop[i]=pop[i>>1]+(i&1);
const labels=Array.from({length:n},(_,i)=>i);
const adj=new Int32Array(n);
let found,low;
function check(R,B,pivot){
 // Explicit four-subsets, checking both colours.
 const take=R|B|(1<<pivot), T=labels.filter(i=>take>>i&1);
 for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const a=T[i],b=T[j],c=T[k],x=red[a][b];
  if(red[a][c]!==x||red[b][c]!==x)continue;
  for(let l=0;l<k;l++){
   const d=T[l];
   if(red[a][d]===x&&red[b][d]===x&&red[c][d]===x)return;
  }
 }
 const L=labels.filter(i=>!(take>>i&1));
 const code=L.map(i=>L.map(j=>red[i][j]).join('')).join('/');
 if(!orbit.has(code)){assert(low);return;}
 found.push([((1<<n)-1)^take,orbit.get(code)]);
}
function chooseBlue(pivot,R,B,F,k){
 if(k===0) return check(R,B,pivot);
 if(pop[F]<k)return;
 const bit=1<<(31-Math.clz32(F));
 chooseBlue(pivot,R,B,F^bit,k);
 chooseBlue(pivot,R,B|bit,F^bit,k-1);
}
function chooseRed(pivot,R,F,k){
 if(k===0){
  for(let t=R;t;t&=t-1)if(pop[adj[31-Math.clz32(t&-t)]&R]!==3)return;
  let B=0;
  for(let i=0;i<pivot;i++)if(!red[pivot][i]&&pop[adj[i]&R]===4)B|=1<<i;
  return chooseBlue(pivot,R,0,B,8);
 }
 if(pop[F]<k)return;
 const a=31-Math.clz32(F), bit=1<<a;
 chooseRed(pivot,R,F^bit,k);
 if(pop[adj[a]&R]<=3)chooseRed(pivot,R|bit,F^bit,k-1);
}
const stats={};
for(let id=0;id<db.length;id++){
 const line=db[id];
 assert.equal(line[0],"W");
 const bits=[];
 for(let c of line.slice(1)){
  const v=c.charCodeAt(0)-63;
  for(let j=5;j>=0;j--)bits.push(v>>j&1);
 }
 assert.equal(bits.length,276);
 let e=0;
 for(let v of bits)e+=v;
 low=e<124;
 adj.fill(0);
 for(let i=1;i<n;++i)for(let j=0;j<i;++j){
  const isRed=1-bits[i*(i-1)/2+j];
  red[i][j]=red[j][i]=isRed;
  if(isRed){adj[i]+=1<<j;adj[j]+=1<<i}
 }
 found=[];
 for(let p=23;p>=16;p--){
  const cand=adj[p]&((1<<p)-1);
  if(p-pop[cand]>=8)chooseRed(p,0,cand,8);
 }
 found.sort((a,b)=>a[0]-b[0]);
 const z=low?[0,0,0]:(stats[e]??=[0,0,0]); ++z[0]; if(found.length)++z[1]; z[2]+=found.length;
 for(let [L,name] of found){
  assert.equal(low?partners[partnerRow++]:answer[row++],[id,e,L.toString(16).padStart(6,'0'),name].join(','));
  if(!low)++tally[name][e-124];
 }
}
assert.equal(row,answer.length);assert.equal(partnerRow,partners.length);
assert.deepEqual(stats,report.stats);
assert.deepEqual(tally,expected);
for(let [threshold,count] of Object.entries(report.shapesAtLeast))
 assert.equal(Object.values(tally).filter(t=>t.slice(threshold-124).some(x=>x>0)).length,count);
console.log("Verified",db.length,"catalogue lines,",row-1,"dense subsets,",partnerRow-1,"partner subsets and",shapes.length,"unlabelled seven-vertex types.");

