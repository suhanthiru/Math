'use strict';
// Negative controls run the verifier as a child process. No file changes.
const assert=require('node:assert/strict'),fs=require('node:fs');
const {spawnSync}=require('node:child_process');
const proof=JSON.parse(fs.readFileSync('proof.json','utf8'));
const first=Object.keys(proof.certs).map(Number).find(Boolean);
function reject(label,mutate,expected){
  const x=structuredClone(proof);
  mutate(x);
  const r=spawnSync(process.execPath,['check.js','-','5'],{
    input:JSON.stringify(x),encoding:'utf8',windowsHide:true
  });
  assert.equal(r.status,1,label+' unexpectedly passed or failed to start');
  assert.match(r.stderr,expected,label+' failed for an unexpected reason');
  console.log('rejected',label);
}
reject('reduced scope',x=>x.max=4,/4 !== 5/);
reject('missing support',x=>delete x.certs[first],/Missing proof for/);
reject('unavailable length',x=>x.certs[first].root=5,/mask&bit\(root\)/);
reject('unproved leaf',x=>x.certs[0].tree=[-1],/Open leaf/);
reject('truncated split',x=>x.certs[0].tree.pop(),/Number.isInteger\(x\)/);
reject('extra branch',x=>x.certs[0].tree.push(-1),/57 !== 58/);
const m=fs.readFileSync('sharp.txt','utf8').trim().split(/\r?\n/);
assert.equal(m.length,43);
for(let x=0;x<43;x++){
  assert.equal(m[x].length,43);
  assert.equal(m[x][x],'0');
  for(let d=1;d<=21;d++){
    const y=(x+d)%43;
    assert.equal(m[x][y],m[y][x]);
    assert.equal(+m[x][y],+(d===5?x<18:[1,2,3,9,11,12,13,15,18,20].includes(d)));
  }
}
assert.deepEqual(require('../controls.js').compare(m).bad,[[0,4,18,23,28,42],[0,4,18,23,37,42]]);
console.log('Sharp example is in P and has the two stated blue fives.');
