import fs from 'node:fs';
import path from 'node:path';
import {dir,summary,continuation,short,polish,record,normalize,save,rand,rnd5} from './run.mjs';
const seeds=JSON.parse(fs.readFileSync(path.join(dir,'insertions.json')));
const best=seeds.flatMap(f=>f.final).sort((a,b)=>a.max-b.max)[0];
const X=Float64Array.from(best.rows.flat());
const active=summary(X).pairs.filter(([c])=>best.max-c<1e-6);
const degrees=Array(41).fill(0);
for(const [,i,j] of active) {degrees[i]++;degrees[j]++;}
console.log('contact degrees',degrees,'edges',active.length);
const runs=[];
for(const [,i,j] of active) {
  // Pull one active pair apart, then ask all other variables to readjust.
  let x=X.slice();
  const step=0.12+rand()*.78;
  for(let k=0;k<5;k++) {
    x[i*5+k]-=step*X[j*5+k];
    x[j*5+k]-=step*X[i*5+k];
  }
  for(let t=0;t<41;t++) {
    const v=rnd5();
    for(let k=0;k<5;k++) x[5*t+k]+=0.012*v[k];
  }
  const y=continuation(normalize(x),short);
  runs.push({i,j,step,...record(y)});
}
runs.sort((a,b)=>a.max-b.max);
const records=runs.filter((a,i)=>!i||a.max-runs[i-1].max>1e-7);
const final=records.slice(0,5).map(({i,j,step,rows})=>({i,j,step,...record(continuation(Float64Array.from(rows.flat()),polish))})).sort((a,b)=>a.max-b.max);
console.log('best', final.map(a=>a.max));
save('contacts',{source:best.max,degrees,edges:active.length,raw:runs.map(({max,i,j,step})=>[i,j,step,max]),final});

