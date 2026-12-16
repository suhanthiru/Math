'use strict';
// Independent replay. Enumerate actual five-sets (no orbit reduction),
// indexed by which length classes must be active for a violation.
// All proof objects are untrusted. No input code is evaluated.
const fs=require('node:fs');
const assert=require('node:assert/strict');
const input=process.argv[2]==='-'?0:(process.argv[2]||'proof.json');
const {max,certs}=JSON.parse(fs.readFileSync(input,'utf8'));
assert(Number.isInteger(max)&&0<=max&&max<=7);
assert.equal(max,+(process.argv[3]||5));
const distance=(x,y)=>Math.min(y-x,43-y+x); // x<y
const bit=d=>2**(d-1);
const red=[1,2,3,9,11,12,13,15,18,20].reduce((m,d)=>m|bit(d),0);
const blue=(2**21-1)^red^bit(5);
const id=(x,y)=>x+y*(y-1)/2;
const lens=new Int32Array(903);
for(let i=0;i<43;i++)for(let j=i+1;j<43;j++)lens[id(i,j)]=bit(distance(i,j));
const indices=new Map(),witness=new Map();
function remember(block,code){
  if(!indices.has(block))indices.set(block,[]);
  indices.get(block).push(code);
}
let count=0;
for(let a=0;a<39;a++) for(let b=a+1;b<40;b++) for(let c=b+1;c<41;c++)
 for(let d=c+1;d<42;d++) for(let e=d+1;e<43;e++){
   count++;
   const f=[a,b,c,d,e];
   let used=0;
   for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)used|=lens[id(f[i],f[j])];
   const code=(((a*43+b)*43+c)*43+d)*43+e;
   remember(used&blue,code);    // possibly all red
   remember(used&red,-code);    // possibly all blue
   if(a!==0 || used&bit(5))continue;
   // For each prospective changed (0,j), collect all sets on which
   // every other edge has the opposite fixed colour.
   for(let j=1;j<5&&f[j]<=21;j++){
     const root=bit(f[j]),opp=(root&blue)?red:blue;
     if((used&~opp)!==root)continue;
     let only=true;
     for(let p=0;p<5;p++)for(let q=p+1;q<5;q++)
       if((p!==0||q!==j)&&lens[id(f[p],f[q])]===root)only=false;
     if(only){
       if(!witness.has(root))witness.set(root,[]);
       witness.get(root).push(used&opp);
     }
   }
 }
assert.equal(count,962598);
function patterns(mask){
  const rows=[];
  for(let part=mask;;part=(part-1)&mask){
    for(let num of indices.get(part)||[]){
      const f=[], row=[Math.sign(num)];
      for(let x=Math.abs(num);f.length<5;x=Math.floor(x/43))f.push(x%43);
      for(let i=1;i<5;i++)for(let j=0;j<i;j++){
        const v=id(f[i],f[j]);
        if(lens[v]&(mask|bit(5)))row.push(v);
      }
      rows.push(row);
    }
    if(!part)break;
  }
  return rows;
}
function replay(mask,record){
  const {root,tree}=record;
  const rows=patterns(mask);
  // Fixed-point lower bound: add the fully matched rows, then
  // sum the smaller count at each edge among all one-hole rows.
  function conflict(assignment){
    const r=new Int32Array(903),b=new Int32Array(903);
    while(true){
      let minCost=0,changed=false;
      r.fill(0);b.fill(0);
      inspect: for(const row of rows){
        const sign=row[0];
        let hole=-1;
        for(let j=1;j<row.length;j++){
          const x=row[j];
          if(!assignment[x]){
            if(hole>=0)continue inspect;
            hole=x;
          }else if(assignment[x]!==sign)continue inspect;
        }
        if(hole<0){if(++minCost>1)return true;}
        else (sign>0?r:b)[hole]++;
      }
      for(let v=0;v<903;v++)minCost+=Math.min(r[v],b[v]);
      if(minCost>1)return true;
      for(let v=0;v<903;v++){
        if(minCost+Math.abs(r[v]-b[v])>1){
          assert(!assignment[v]);
          assignment[v]=r[v]>b[v]?-1:1;
          changed=true;
        }
      }
      if(!changed)return false;
    }
  }
  let cursor=0;
  function branch(assignment){
    const x=tree[cursor++];
    assert(Number.isInteger(x)&&x>=-1&&x<903);
    // With stronger propagation, a whole subtree might be redundant.
    if(assignment && conflict(assignment))assignment=null;
    if(x===-1){
      assert.equal(assignment,null,'Open leaf, mask '+mask+' index '+(cursor-1));
      return;
    }
    const i=x%43,j=(i+Math.floor(x/43)+1)%43;
    const v=id(Math.min(i,j),Math.max(i,j));
    assert(lens[v]&(mask|bit(5)));
    for(const sign of [-1,1]){
      if(!assignment||assignment[v]===-sign)branch(null);
      else{
        const next=assignment.slice();
        next[v]=sign;
        branch(next);
      }
    }
  }
  const init=new Int8Array(903);
  assert(Number.isInteger(root)&&0<=root&&root<=21);
  if(mask){
    assert(root>0&&(mask&bit(root)));
    init[id(0,root)]=(bit(root)&red)?-1:1;
  }else assert.equal(root,0);
  branch(init);
  assert.equal(cursor,tree.length);
  return cursor;
}
const stats=Array.from({length:max+1},(_,k)=>({k,all:0,trees:0,nodes:0,largest:0}));
let cases=0;
for(let mask=0;mask<2**21;mask++){
  if(mask&bit(5))continue;
  let size=0;
  for(let m=mask;m;m&=m-1)size++;
  if(size>max)continue;
  const s=stats[size];s.all++;
  let forced=0;
  for(let m=mask;m;m&=m-1){
    for(const t of witness.get(m&(-m))||[])if(!(t&mask))forced++;
  }
  if(forced>1)continue;
  assert(Object.hasOwn(certs,mask),'Missing proof for '+mask);
  const length=replay(mask,certs[mask]);
  cases++;s.trees++;s.nodes+=length;s.largest=Math.max(s.largest,length);
}
assert.equal(cases,Object.keys(certs).length);
console.table(stats);
console.log('All cases verified through '+max+' extra lengths.');
