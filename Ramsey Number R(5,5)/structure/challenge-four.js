'use strict';
// Negative controls for the four-vertex replacement checker.
const assert=require('node:assert/strict'),fs=require('node:fs');
const {spawnSync}=require('node:child_process');
const first=fs.readFileSync('../star.cert','utf8').split(/\r?\n/)[0];
const tmp='probe-'+process.pid+'.txt';
function reject(label,contents,msg){
  fs.writeFileSync(tmp,contents+'\n',{flag:'wx'});
  try{
    const r=spawnSync(process.platform==='win32'?'.\\four.exe':'./four',[tmp],
      {encoding:'utf8',windowsHide:true});
    if(r.error)throw r.error;
    assert.equal(r.status,1,label+' unexpectedly passed or failed to start');
    assert(r.stderr.includes(msg),label+' failed for an unexpected reason '+r.stderr);
    console.log('rejected',label);
  }finally{fs.unlinkSync(tmp);}
}
reject('missing orbits',first,'incomplete input');
reject('duplicate orbit',first+'\n'+first,'invalid orbit');
reject('unsupported orbit','0','invalid orbit');
reject('lost row',first.trim().split(/\s+/).slice(0,-1).join(' '),'row mismatch');
reject('extra row',first+' 0','row mismatch');
