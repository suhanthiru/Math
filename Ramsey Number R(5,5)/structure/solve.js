'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const N=43, variables=903, free=1<<4;
const color=Array.from({length:21},(_,i)=>i===4 ? 0 :
    [1,2,3,9,11,12,13,15,18,20].includes(i+1) ? 1 : -1);
const classes=color.map((_,i)=>i).filter(d=>color[d]);
const buckets=new Map(), witnesses=classes.map(()=>[]); witnesses[20]=[];
// Exactly one representative per orbit: translate so the vertex sum is 0.
// Class d = distance d+1. Variable 43*d+x joins x to x+d+1.
let orbits=0;
function register(f){
  const edges=[];
  let red=0,blue=0,countR=0,countB=0;
  for(let j=1;j<5;j++)for(let i=0;i<j;i++){
    const v=f[j]-f[i], d=Math.min(v,N-v)-1;
    edges.push(d*N+(v<=21?f[i]:f[j]));
    if(color[d]===1){red|=1<<d;countR++;}
    if(color[d]===-1){blue|=1<<d;countB++;}
  }
  if(countR+countB===10){
    if(countR===1)witnesses[Math.log2(red)].push(blue);
    if(countB===1)witnesses[Math.log2(blue)].push(red);
  }
  for(let sign of [1,-1]){
    const key=sign===1?blue:red;
    if(!buckets.has(key))buckets.set(key,[]);
    buckets.get(key).push({sign,edges});
  }
  orbits++;
}
for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)for(let c=b+1;c<N;c++)
 for(let d=c+1;d<N;d++){
   const e=(4*N-a-b-c-d)%N;
   if(e>d)register([a,b,c,d,e]);
 }
assert.equal(orbits,22386);
assert.equal(witnesses.flat().length,235);

function clauses(mask){
  const out=[];
  for(let key=mask;;key=(key-1)&mask){
    for(let {sign,edges} of buckets.get(key)||[]){
      const open=edges.filter(v=>(mask|free)&(1<<Math.floor(v/N)));
      for(let t=0;t<N;t++){
        const row=open.map(v=>v%N+t<N?v+t:v+t-N);
        row.sign=sign;
        out.push(row);
      }
    }
    if(key===0)break;
  }
  out.sort((a,b)=>a.length-b.length);
  return out;
}
function prove(mask,root){
  const rows=clauses(mask);
  const val=new Int8Array(variables),stack=[],tree=[];
  const pos=new Int16Array(variables),neg=new Int16Array(variables);
  let nodes=0;
  const weights=new Float64Array(variables*2);
  function put(v,s){assert(!val[v]);val[v]=s;stack.push(v);}
  function propagate(){
    for(;;){
      let paid=0,choice=-1,best=11,forced=false,opp=0;
      pos.fill(0);neg.fill(0);
      next:for(const row of rows){
        const s=row.sign;
        let v=-1,n=0;
        for(let j=0;j<row.length;j++){
          const a=row[j];
          if(val[a]===-s)continue next;
          if(!val[a]){v=a;if(++n>=best && n>1)continue next;}
        }
        if(!n){if(++paid+opp>1)return -1;continue;}
        if(n===1){
          const p=s===1?pos:neg,t=s===1?neg:pos;
          if(!p[v]++ && t[v] && ++opp+paid>1)return -1;
        }
        if(n<best){best=n;choice=v;}
      }
      if(best===11)throw new Error('model: '+JSON.stringify([...val]));
      if(best===1){
        for(let i=0;i<variables;i++){
          if(!pos[i]&&!neg[i])continue;
          if(pos[i]&&neg[i]&&pos[i]===neg[i]){if(pos[i]>1)return -1;choice=i;continue;}
          if(paid||opp||pos[i]+neg[i]>1){
            put(i,pos[i]>neg[i]?-1:1);forced=true;
          }
        }
      }
      if(!forced){
        weights.fill(0);
        weigh:for(const row of rows){
          const s=row.sign,off=s===1?0:variables;
          let n=0;
          for(let j=0;j<row.length;j++){
            if(val[row[j]]===-s)continue weigh;
            if(!val[row[j]]&&++n>best+2)continue weigh;
          }
          const weight=64>>(3*(n-best));
          for(let j=0;j<row.length;j++)weights[off+row[j]]+=weight;
        }
        let high=-1;
        for(let i=0;i<variables;i++)if(!val[i]){
          const score=(weights[i]+1)*(weights[i+variables]+1);
          if(score>high){high=score;choice=i;}
        }
        return choice;
      }
    }
  }
  function visit(){
    if(++nodes>limit)throw new Error('budget');
    const k=stack.length,choice=propagate();
    if(choice!==-1){
      tree.push(choice);
      const j=stack.length;
      for(const s of [-1,1]){
        put(choice,s);visit();
        val[stack.pop()]=0;assert.equal(stack.length,j);
      }
    }else tree.push(-1);
    while(stack.length>k)val[stack.pop()]=0;
  }
  if(root!==-1)put(root*N,-color[root]);
  visit();
  return {root:root+1,tree};
}
const max=+(process.argv[2]||5),limit=+(process.argv[3]||1500);
assert(Number.isInteger(max)&&0<=max&&max<=7&&Number.isInteger(limit)&&limit>0);
const tally=[],certs={};
for(let k=0;k<=max;k++){
  let all=0,live=0,nodes=0,biggest=0,hard=[];
  function enumerate(start,left,arr,mask){
    if(left){
      for(let j=start;j<=20-left;j++)enumerate(j+1,left-1,[...arr,classes[j]],mask|(1<<classes[j]));
      return;
    }
    all++;
    let missing=0,best=-1,root=-1;
    for(const d of arr){
      const lost=witnesses[d].filter(c=>!(c&mask)).length;
      if((missing+=lost)>1)return;
      let score=lost*1e4+witnesses[d].length;
      if(score>best){root=d;best=score;}
    }
    live++;
    try{
      // Search heuristics only. Each root must be one of the active lengths.
      const preferred={8515:2,6786:8,655460:3,102436:6};
      if(preferred[mask])root=preferred[mask]-1;
      assert(root===-1 ? !mask : !!(mask&(1<<root)));
      const proof=prove(mask,root);
      certs[mask]=proof;
      nodes+=proof.tree.length;
      biggest=Math.max(biggest,proof.tree.length);
    }catch(e){
      if(e.message!=='budget')throw e;
      hard.push(mask);
    }
  }
  enumerate(0,k,[],0);
  tally.push({k,all,live,nodes,biggest,hard:hard.length});
  console.log(tally[k],hard.slice(0,10));
  assert(!hard.length,'Incomplete search, raise node budget');
}
fs.writeFileSync(process.argv[4]||'recomputed.json',JSON.stringify({max,certs})+'\n');
