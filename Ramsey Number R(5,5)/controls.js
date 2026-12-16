'use strict';
const fs=require('node:fs'), assert=require('node:assert/strict');
const read=path=>fs.readFileSync(path,'utf8').trimEnd().split(/\r?\n/);
function matrix(path) {
  const m=read(path), n=m.length;
  assert(n>=5 && m.every((r,i)=>r.length===n && /^[01]+$/.test(r) &&
    r[i]==='0' && m.every((s,j)=>s[i]===r[j])));
  return m;
}
// Exhaustive, direct matrix scan in decreasing order, counting even mixed sets.
function scan(m) {
  let seen=0, bad=[];
  for(let e=4;e<m.length;e++)for(let d=3;d<e;d++)for(let c=2;c<d;c++)
    for(let b=1;b<c;b++)for(let a=0;a<b;a++){
      seen++;
      const x=m[e][d];
      if(x===m[e][c] && x===m[e][b] && x===m[e][a] && x===m[d][c] &&
         x===m[d][b] && x===m[d][a] && x===m[c][b] && x===m[c][a] && x===m[b][a])
        bad.push([+x,a,b,c,d,e]);
    }
  return {seen,bad:bad.sort()};
}
function subsets(n,k,call,a=[],lo=0){
  if(a.length===k)return call(a);
  for(let i=lo;i<=n-k+a.length;i++){
    a.push(i);subsets(n,k,call,a,i+1);a.pop();
  }
}
const id=(i,j)=>j*(j-1)/2+i+1; // i<j
function cnf(n,emit) {
  const pairs=[]; subsets(5,2,p=>pairs.push(p.slice()));
  subsets(n,5,V=>{
    const x=pairs.map(([i,j])=>id(V[i],V[j]));
    emit(x,V); emit(x.map(l=>-l),V);
  });
}
function compare(m){
  const n=m.length, truth=[null], bad=[];
  for(let j=1;j<n;j++) for(let i=0;i<j;i++)truth.push(+m[i][j]);
  let clauses=0;
  cnf(n,(lits,V)=>{
    clauses++;
    if(!lits.some(l=>truth[Math.abs(l)]===(l>0?1:0)))bad.push([+(lits[0]<0),...V]);
  });
  const direct=scan(m);
  assert.deepEqual(bad.sort(),direct.bad);
  assert.equal(clauses,2*direct.seen);
  assert.equal(clauses,n*(n-1)*(n-2)*(n-3)*(n-4)/60);
  return {n,variables:truth.length-1,clauses,...direct};
}
function g6(s){
  const n=s.charCodeAt(0)-63;
  assert(n===42 && s.length===145 && /^[?-~]+$/.test(s));
  const m=Array.from({length:n},()=>Array(n).fill(0));
  let k=0;
  for(let j=1;j<n;j++)for(let i=0;i<j;i++,k++)
    m[i][j]=m[j][i]=(s.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6)&1;
  assert.equal((s.charCodeAt(144)-63)&7,0);
  return m.map(r=>r.join(''));
}
function main(){
  const args=process.argv.slice(2);
  if(args[0]==='dimacs'){
    const n=Number(args[1]);assert(Number.isInteger(n)&&n>=5&&n<=46);
    const fd=fs.openSync(args[2],'wx');
    let buf='p cnf '+n*(n-1)/2+' '+n*(n-1)*(n-2)*(n-3)*(n-4)/60+'\n';
    cnf(n,c=>{buf+=c.join(' ')+' 0\n'; if(buf.length>=1048576){fs.writeFileSync(fd,buf);buf='';}});
    fs.writeFileSync(fd,buf);fs.closeSync(fd);return;
  }
  if(args.length){for(const f of args)console.log(f,JSON.stringify(compare(matrix(f))));return;}
  for(let x=0;x<1024;x++){
    const a=Array.from({length:5},()=>Array(5).fill(0));
    let k=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)a[i][j]=a[j][i]=x>>k++&1;
    assert.equal(compare(a.map(r=>r.join(''))).bad.length,+(x===0||x===1023));
  }
  for(const table of [15,16]){
    const r=compare(matrix('data/s'+table+'.txt'));
    assert.equal(r.n,table+27);
    assert.deepEqual(r.bad,table===15?[]:[[0,6,12,17,36,42],[0,6,12,31,36,42]]);
    console.log('S'+table, JSON.stringify(r));
  }
  const lines=read('data/catalogue.g6');assert.equal(lines.length,328);
  const m=g6(lines[0]);const result=compare(m);
  assert.equal(result.bad.length,0);console.log('catalogue line 1',JSON.stringify(result));
}
if(require.main===module)main();
module.exports={scan,read,matrix,g6,subsets,compare};
