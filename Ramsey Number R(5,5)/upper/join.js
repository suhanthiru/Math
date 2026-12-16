'use strict';
process.chdir(__dirname);
const fs=require('fs'),read=f=>fs.readFileSync(f,'ascii').trimEnd().split(/\r?\n/);
const db=read('r45_24.g6'), shapes=read('shapes.csv').slice(1).map(l=>l.split(','));
const cols=shapes.map(()=>[]);
for(let line of read('subsets.csv').slice(1).concat(read('partners.csv').slice(1))){
 const [id,e,m,s]=line.split(','),i=shapes.findIndex(c=>c[0]===s);
 cols[i].push({id,e:+e,m});
}
function profile({id,e,m}){
 const S=parseInt(m,16),v=Array.from({length:24},(_,i)=>i),L=v.filter(i=>S>>i&1),A=v.filter(i=>!(S>>i&1));
 const u=db[id],b=(a,b)=>{if(a===b)return 0;let j=Math.max(a,b),i=Math.min(a,b),k=i+j*(j-1)/2;return (u.charCodeAt(1+(k/6|0))-63)>>(5-k%6)&1};
 const deg=L.map(i=>L.filter(j=>b(i,j)).length),def=L.map(i=>8-A.filter(j=>b(i,j)).length);
 const adj=L.map(i=>L.map(j=>b(i,j)));
 const pair=L.map(i=>L.map(j=>A.filter(a=>b(i,a)===b(i,j)&&b(j,a)===b(i,j)).length));
 const base=L.map(i=>L.map(j=>2*b(i,j)+L.filter(a=>a!==i&&a!==j&&b(i,a)===b(i,j)&&b(j,a)===b(i,j)).length));
 return {id,e,m,deg,def,adj,pair,base};
}
function test(a,b){
 // Match equal internal-blue degrees, checking adjacency and codegree locally.
 function rec(p,used){
  const i=p.length;
  if(i===7)return p.slice();
  outer:for(let j=0;j<7;++j)if(!(used>>j&1)&&a.deg[i]===b.deg[j]&&a.def[i]+b.def[j]<=a.deg[i]){
   for(let k=0;k<i;++k)if(a.adj[i][k]!==b.adj[j][p[k]]||a.pair[i][k]+b.pair[j][p[k]]+a.base[i][k]>13)continue outer;
   p.push(j);const res=rec(p,used|1<<j);p.pop(); if(res)return res;
  }
  return false;
 }
 return rec([],0);
}
const results=[];for(let [ix,entries] of cols.entries()){const group=entries.map(profile);
 if(!group.length)continue;
 group.sort((a,b)=>b.e-a.e);
 let score=0,hit=0;
 const byProf=new Map();
 for(let a of group){
  a.short=[...new Set(a.deg)].sort().flatMap(d=>a.deg.map((s,k)=>s===d?a.def[k]:-1).filter(t=>t>=0).sort());
  const key=a.short.join('/');if(!byProf.has(key))byProf.set(key,[]);
  byProf.get(key).push(a);
 }
 // A match must pair deficits to sum at most the common blue degree.
 // Within each degree group the increasing/decreasing pairing minimizes
 // the maximum sum by the exchange argument. This is only a prefilter.
 const gs=[...byProf.values()];let tries=0;
 outer:for(let g of gs)for(let h of gs){
  const u=g[0],v=h[0], ds=u.deg.slice().sort();
  const hh=[...new Set(ds)].flatMap(d=>v.deg.map((s,k)=>s===d?v.def[k]:-1).filter(t=>t>=0).sort().reverse());
  if(u.short.some((x,i)=>x+hh[i]>ds[i]))continue;
  for(let a of g)for(let b of h){
   if(a.e+b.e<=Math.max(247,score))break;
   tries++;
   const p=test(a,b); if(p){
    score=a.e+b.e;hit=[+a.id,a.m,+b.id,b.m,p];break outer;
   }
  }
 }
 results.push({type:ix+1,red:shapes[ix][0],copies:entries.length,tests:tries,witness:hit||null});
 console.log(ix+1,entries.length,tries,hit?'survives':'excluded');
}
const content=JSON.stringify(results,null,2)+'\n';
if(process.argv[2]==='--generate')fs.writeFileSync('join.json',content);
else require('node:assert/strict').equal(fs.readFileSync('join.json','ascii'),content);
