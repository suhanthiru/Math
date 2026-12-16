'use strict';
const assert=require('node:assert/strict');
const {subsets}=require('./controls');
function template() {
  const red=new Set([1,2,3,9,11,12,13,15,18,20]);
  const edges=[], unknown=[], lookup=Array.from({length:43},()=>[]);
  for(let a=1;a<=42;a++)for(let b=a+1;b<=42;b++){
    const d=Math.min(b-a,43-b+a);
    const id=edges.length;
    const e={a,b,id,col:d===5?-1:+red.has(d)};
    edges.push(e);lookup[a][b]=e;
  }
  function witnessCounts(){
    const counts=Array(861).fill(0);
    subsets(43,5,A=>{
      if(!A[0])return;
      let sum=0,first=[0,0];
      for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
        const e=lookup[A[i]][A[j]];
        if(e.col===-1)return;
        sum+=e.col;first[e.col]=e.id;
      }
      if(sum===1||sum===9)counts[first[+(sum===1)]]++;
    });
    return counts;
  }
  const sum=c=>c.reduce((a,b)=>a+b,0);
  const before=witnessCounts();assert.equal(sum(before),8930);
  const free=edges.filter(e=>e.col!==-1&&!before[e.id]);
  assert.deepEqual(free.map(e=>e.a),[2,3,10,12,14,17]);
  for(const e of free){assert.equal(e.a+e.b,43);e.col=-1;}
  const after=witnessCounts();assert.equal(sum(after),8422);
  for(const e of edges)if(e.col===-1){e.v=unknown.length;unknown.push(e);}else assert(after[e.id]);
  assert.equal(unknown.length,47);
  return {edges,unknown,lookup};
}
function baseline(){
  const {unknown,lookup}=template();
  const order=i=>(i*26)%43;
  unknown.sort((x,y)=>Math.max(order(x.a),order(x.b))-Math.max(order(y.a),order(y.b)));
  unknown.forEach((e,i)=>e.v=i);
  const terms=[];
  subsets(43,5,A=>{
    if(!A[0])return;
    let t=-1,vars=[];
    for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
      const e=lookup[A[i]][A[j]];
      if(e.col===-1)vars.push(e.v);
      else if(t!==-1 && t!==e.col)return;
      else t=e.col;
    }
    assert(t!==-1 && vars.length>0);terms.push([t,...vars]);
  });
  assert.equal(terms.length,206);assert.equal(new Set(terms.map(String)).size,132);
  const byLast=unknown.map(()=>[]),bits=Array(47),counts=[0,0];
  for(const [c,...vars] of terms)byLast[Math.max(...vars)].push([c,vars]);
  function branch(k,loss){
    if(k===47){counts[loss]++;return;}
    for(let c=0;c<2;c++){
      bits[k]=c;
      let cost=loss;
      for(const [t,V] of byLast[k])if(c===t && V.every(i=>bits[i]===t))cost++;
      if(cost<=1)branch(k+1,cost);
    }
  }
  branch(0,0);
  assert.deepEqual(counts,[540,7052]);
  console.log(JSON.stringify({before:8930,after:8422,free:47,occurrences:206,patterns:132,clean:counts[0],one:counts[1]}));
}
if(require.main===module)baseline();
module.exports={template};

