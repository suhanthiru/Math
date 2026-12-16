// Deliberately corrupt the certificate in memory. Never modify trees.txt.
'use strict';
const fs=require('node:fs'), vm=require('node:vm');
const assert=require('node:assert/strict');
const original=fs.readFileSync('trees.txt','utf8').trim().split(/\r?\n/);
const checker=new vm.Script(fs.readFileSync('verify.cjs','utf8'));
for (const defect of ['omit','false_leaf','truncated_tree']){
  const rows=original.slice();
  if(defect==='omit')rows.shift();
  else rows[0]=rows[0].replace(/\S+$/,defect==='false_leaf'?'ff':'01ff');
  const testfs={readFileSync(name){
    assert.equal(name,'trees.txt');
    return rows.join('\n');
  }};
  let error;
  try{
    checker.runInNewContext({Buffer,require:t=>t==='node:fs'?testfs:require(t),console:{log(){}}});
  }catch(e){ error=e; }
  assert.equal(error?.code,'ERR_ASSERTION');
  if(defect==='omit')assert.equal(error.actual,1328572);
  if(defect==='false_leaf')assert.match(error.message,/unproved leaf at tree 1/);
  if(defect==='truncated_tree')assert.match(error.message,/pos<words.length/);
  console.log('Rejected '+defect);
}
