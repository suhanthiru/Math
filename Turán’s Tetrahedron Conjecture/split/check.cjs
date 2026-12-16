// Integer-only replay. No modules shared with search.cjs. Enumerate from
// distinct-colour triples first, then use maximal cliques of allowed arcs.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const crypto = require("node:crypto");
function check(ok, msg) { if (!ok) throw Error(msg); }
const file = fs.readFileSync(process.argv[2]==="-" ? 0 :
  (process.argv[2] || path.join(__dirname, "cones.txt.gz")));
const payload = zlib.gunzipSync(file);
console.log("SHA256 (uncompressed)", crypto.createHash("sha256").update(payload).digest("hex"));
const rows = payload.toString("ascii").trimEnd().split("\n").map(s => s.split(" "));
for (const row of rows) check(row.length===4 && /^[1-6]$/.test(row[0]), "bad row");
for (let n=1; n<=6; ++n) verify(n, rows.filter(r => +r[0]===n));

function verify(n, records) {
  const V = Array.from({length:n},(_,i)=>i);
  const s = n*n, pairs = [], arcs = [], triples = [];
  for (let a of V) for (let b of V) {
    if (a<b) pairs.push([a,b]);
    if (a!==b) arcs.push([a,b]);
    for (let c of V) if (a<b && b<c) triples.push([a,b,c]);
  }
  pairs.sort(([a,b],[c,d]) => b-d || a-c);
  triples.sort(([a,b,c],[d,e,f]) => c-f || b-e || a-d);
  const aBit = (i,j) => 1<<arcs.findIndex(([a,b])=>a===i && b===j);
  const tBit = (i,j,k) => 1<<triples.findIndex(t=>t.includes(i)&&t.includes(j)&&t.includes(k));
  const stats = {n, records:records.length, rainbow:0, labelled:0, anchors:0,
                 nodes:0, depth:0, mass:0, curvature:0, degree:0, mixed:0};
  const full = (1<<arcs.length)-1, limit=1<<triples.length;
  const tetra = [];
  for (let [i,j,k] of triples) for (let l=k+1; l<n; l++)
    tetra.push(tBit(i,j,k)|tBit(i,j,l)|tBit(i,k,l)|tBit(j,k,l));

  // For each possible set of rainbow edges, save every transporter mapping
  // it to its orbit's first representative, by applying inverse permutations.
  const inverseMaps = [], tMaps = [];
  function permute(p) {
    if (p.length<n) {
      for (let v of V) if (!p.includes(v)) permute([...p,v]);
      return;
    }
    inverseMaps.push(arcs.map(([i,j])=>aBit(p.indexOf(i),p.indexOf(j))));
    tMaps.push(triples.map(([i,j,k])=>tBit(p[i],p[j],p[k])));
  }
  permute([]);
  function relabel(mask,map) {
    let y=0;
    while (mask) {
      y |= map[31-Math.clz32(mask&-mask)];
      mask &= mask-1;
    }
    return y;
  }
  const lookup = new Array(limit), orbits = [];
  for (let r=0; r<limit; r++) {
    if (lookup[r] || tetra.some(t=>(r&t)===t)) continue;
    const orbit = {r, size:0, certified:new Set()};
    orbits.push(orbit);
    for (let p=0; p<tMaps.length; p++) {
      const e = relabel(r,tMaps[p]);
      if (!lookup[e]) { lookup[e]={orbit, maps:[]}; orbit.size++; }
      lookup[e].maps.push(inverseMaps[p]);
    }
  }
  stats.rainbow=orbits.length;

  // Records use a directed mask for iij, and a colex mask for ijk.
  // The tensor is constructed directly by checking all ordered triples.
  for (let [,ds,es,b64] of records) {
    const d=+ds, e=+es;
    check(Number.isInteger(d) && d>=0 && d<=full && Number.isInteger(e)
          && e>=0 && e<limit && lookup[e], "invalid mask");
    const table = new Int32Array(n*s);
    for (let i of V) for (let j of V) for (let k of V) {
      let edge = false;
      if (i===j && j===k) edge = false;
      else if (i===j) edge = d & aBit(i,k);
      else if (i===k) edge = d & aBit(i,j);
      else if (j===k) edge = d & aBit(j,i);
      else edge = e & tBit(i,j,k);
      table[i*s+j*n+k] = edge ? -4 : 5;
    }
    replay(table, Buffer.from(b64,"base64"));
    for (let map of lookup[e].maps)
      lookup[e].orbit.certified.add(relabel(d,map));
  }

  // Given rainbow edges, feasible arc sets are cliques of a graph on ordered
  // pairs. Opposite arcs and forks completed by a rainbow are incompatible.
  for (const {r,size,certified} of orbits) {
    const neighbors = new Int32Array(arcs.length);
    for (const [p,[a,b]] of arcs.entries()) for (const [q,[c,d]] of arcs.entries()) {
      if (p===q || (a===d && b===c) || (a===c && (r&tBit(a,b,d)))) continue;
      neighbors[p] |= 1<<q;
    }
    const needs = [];
    for (const [h,[a,b,c]] of triples.entries()) {
      const f = 1<<h;
      if (r&f || tetra.some(t=>((r|f)&t)===t)) continue;
      needs.push([aBit(a,b)|aBit(a,c), aBit(b,a)|aBit(b,c), aBit(c,a)|aBit(c,b)]);
    }
    let found=0;
    function maximal(d) {
      for (let i=0; i<needs.length; i++) {
        const f = needs[i];
        if ((f[0]&d)!==f[0] && (f[1]&d)!==f[1] && (f[2]&d)!==f[2]) return;
      }
      check(certified.delete(d), "maximal template missing or duplicated: "+[n,r,d]);
      found++;
    }
    // Bron-Kerbosch with a pivot. P = candidates, X = previously processed.
    function visit(d,P,X) {
      if (!P) {
        if (!X) maximal(d);
        return;
      }
      const pivot=31-Math.clz32(P|X);
      let choices=P&~neighbors[pivot];
      while (choices) {
        const bit=choices&-choices, adj=neighbors[31-Math.clz32(bit)];
        visit(d|bit,P&adj,X&adj);
        P ^= bit;
        X |= bit;
        choices ^= bit;
      }
    }
    visit(0,full,0);
    check(certified.size===0,"spurious pattern in trace");
    stats.labelled += size*found;
  }
  console.log(JSON.stringify(stats));

  function replay(D,proof) {
    if (proof[0]===255) {
      check(proof.length===4+n && proof[1]<n && proof[2]<n && proof[3]<n,"anchors");
      for (let a of V) for (let b of V) {
        check(proof[4+a]<3, "bad group");
        let score=0;
        for (let h=1; h<=3; h++) if (D[s*proof[h]+a*n+b]<0) score++;
        check(score <= (proof[4+a]===proof[4+b] ? 1 : 2), "invalid anchor proof");
      }
      const core = Array.from(proof.slice(1,4));
      check(core.every((u,t) => proof[4+u]===t &&
            core.filter(v => D[s*u+n*u+v]<0).length===1), "invalid anchor cycle");
      check(D[s*core[0]+n*core[1]+core[2]]<0,"missing anchor rainbow");
      stats.anchors++;
      return;
    }
    // Columns are rays, stored as consecutive vectors. All computations
    // use integers of magnitude <= 5*10^12 or smaller (including partial sums).
    const R = new Int32Array(s), lengths = new Int32Array(n).fill(1);
    const M = new Float64Array(s), U = new Float64Array(s);
    for (let i of V) R[i*n+i]=1;
    let offset=0;
    function branch(i,j,h) {
      const u = i*n, v = j*n;
      lengths[i]+=lengths[j];
      check(lengths[i]<=10000, "ray too large");
      stats.mass=Math.max(stats.mass,lengths[i]);
      for (let k=0; k<n; k++) R[u+k]+=R[v+k];
      node(h+1);
      for (let k=0; k<n; k++) R[u+k]-=R[v+k];
      lengths[i]-=lengths[j];
    }
    function node(h) {
      check(h<=100 && offset<proof.length,"incomplete tree");
      stats.nodes++;
      stats.depth=Math.max(stats.depth,h);
      const op=proof[offset++];
      if (op<pairs.length) {
        const [i,j]=pairs[op];
        branch(i,j,h);
        branch(j,i,h);
        return;
      }
      if (op>=32 && op<32+pairs.length) {
        const [i,j]=pairs[op-32];
        for (let a=0; a<s; a+=n) {
          let z=0;
          for (let k=0; k<n; k++)
            z+=R[a+k]*(D[k*s+i*n+i]+D[k*s+j*n+j]-2*D[k*s+i*n+j]);
          check(z<=0,"curvature failure");
        }
        stats.curvature++;
        return;
      }
      if (op>=64 && op<64+n) {
        const start=(op-64)*s;
        for (let ij=0; ij<s; ij++) M[ij]=D[start+ij];
        stats.degree++;
      } else if (op>=96 && op<96+n) {
        const pos=(op-96)*n;
        for (let ij=0; ij<s; ij++) {
          let z=0;
          for (let k=0; k<n; k++) z+=R[pos+k]*D[k*s+ij];
          M[ij]=z;
        }
        stats.mixed++;
      } else throw Error("bad opcode");
      // Recompute the full bilinear form at the leaf, from scratch.
      for (let a=0; a<s; a+=n) for (let i=0; i<n; i++) {
        let z=0;
        for (let j=0; j<n; j++) z+=M[i*n+j]*R[a+j];
        U[a+i]=z;
      }
      for (let a=0; a<s; a+=n) for (let b=0; b<=a; b+=n) {
        let z=0;
        for (let j=0; j<n; j++) z+=U[a+j]*R[b+j];
        check(z>=0 && (a!==b || z>0),"degree failure");
      }
    }
    node(0);
    check(offset===proof.length,"trailing data");
  }
}

