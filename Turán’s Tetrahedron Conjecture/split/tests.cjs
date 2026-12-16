// Brute-force small palettes from the definition and check failure modes.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const assert = require("node:assert/strict");
const {spawnSync} = require("node:child_process");
const checker = path.join(__dirname,"check.cjs");
const archive = path.join(__dirname,"cones.txt.gz");
const prefix = zlib.gunzipSync(fs.readFileSync(archive))
  .toString().split("\n").filter(s=>/^[1-4] /.test(s)).map(s=>s.split(" "));

function runFailure(change,expected) {
  const rows=prefix.map(r=>r.slice());
  change(rows);
  const input=zlib.gzipSync(rows.map(r=>r.join(" ")).join("\n")+"\n");
  const test=spawnSync(process.execPath,[checker,"-"],{input,encoding:"utf8"});
  assert.equal(test.status,1);
  assert(test.stderr.includes("Error: "+expected),test.stderr);
  console.log("rejected:",expected);
  return test.stdout;
}
const proof=(pattern,bytes)=>rows=>{
  const r=rows.find(t=>t.slice(0,3).join(" ")===pattern);
  r[3]=Buffer.from(bytes).toString("base64");
};
runFailure(proof("2 1 0",[0,64]),"incomplete tree");
runFailure(proof("2 1 0",[64]),"degree failure");
runFailure(proof("2 1 0",[32]),"curvature failure");
runFailure(proof("3 25 1",[255,2,1,0,0,0,0]),"invalid anchor proof");
// Omit all five- and six-colour rows. The checker still has to detect the gap.
const report = runFailure(()=>{},"maximal template missing");
const results = report.trim().split(/\r?\n/).slice(1).map(JSON.parse);
assert.equal(results.length,4);
for (const {n,labelled} of results) {
  // Use every multiset of size three, including iii, and all four-slot tests.
  function multisets(k,lo=0) {
    if (k===0) return [""];
    let out=[];
    for (let i=lo; i<n; i++) for (const t of multisets(k-1,i)) out.push(i+t);
    return out;
  }
  const triples=multisets(3);
  const forbidden=multisets(4).map(t=>{
    let mask=0;
    for (let i=0;i<4;i++) mask|=1<<triples.indexOf(t.slice(0,i)+t.slice(i+1));
    return mask;
  });
  const free=mask=>forbidden.every(f=>(mask&f)!==f);
  const total=1<<triples.length;
  let maximal=0,admissible=0;
  for (let mask=0; mask<total; mask++) if (free(mask)) {
    admissible++;
    if (!triples.some((_,i)=>!(mask&(1<<i))&&free(mask|(1<<i)))) maximal++;
  }
  assert.equal(maximal,labelled);
  console.log({n,total,admissible,maximal});
}
