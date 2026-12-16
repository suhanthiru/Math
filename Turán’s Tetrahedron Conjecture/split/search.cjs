// Generate a short, untrusted proof trace. The separate checker verifies every
// leaf and counts labelled maximal patterns by a different enumeration.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const range = n => Array.from({length:n},(_,i)=>i);
const out = [];
for (let n = 1; n <= 6; n++) generate(n);
const payload = Buffer.from(out.join("\n") + "\n");
fs.writeFileSync(path.join(__dirname, "cones.txt.gz"), zlib.gzipSync(payload, {level:9}));

function generate(n) {
  const V = range(n), s = n*n;
  const arc = (i,j) => 1 << (i*(n-1) + j - (j>i));
  const triples = [], pairs = [], forbidden = [];
  for (let i of V) for (let j of range(i)) {
    pairs.push([i,j]);
    for (let k of range(j)) {
      triples.push([i,j,k]);
      for (let l of range(k)) {
        const v = [i,j,k,l];
        forbidden.push(triples.reduce((a,t,h) =>
          a | (t.every(x => v.includes(x)) ? 1<<h : 0), 0));
      }
    }
  }

  // Add one colour at a time, deduplicating arc systems up to permutation.
  let orientations = [0], permutations = [[]];
  for (let m = 1; m <= n; m++) {
    permutations = permutations.flatMap(p =>
      range(m).map(k => p.slice(0,k).concat(m-1,p.slice(k))));
    const seen = m === 6 ? new Uint8Array(1<<27) : new Set();
    const next = [];
    function add(d) {
      if (m===6 ? seen[d>>>3] & (1<<(d&7)) : seen.has(d)) return;
      next.push(d);
      for (let p of permutations) {
        let dd = 0;
        for (let bits=d; bits; bits&=bits-1) {
          const t = 31-Math.clz32(bits&-bits);
          const i = Math.floor(t/(n-1)), j = t%(n-1);
          dd |= arc(p[i],p[j+(j>=i)]);
        }
        if (m===6) seen[dd>>>3] |= 1<<(dd&7);
        else seen.add(dd);
      }
    }
    function extend(i,d) {
      if (i===m-1) return add(d);
      extend(i+1,d);
      extend(i+1,d|arc(i,m-1));
      extend(i+1,d|arc(m-1,i));
    }
    for (const d of orientations) extend(0,d);
    orientations = next;
  }

  const stats = {n, orientations:orientations.length, records:0, nodes:0};
  for (let d of orientations) {
    const has = (i,j) => i!==j && !!(arc(i,j)&d);
    let available = 0;
    const witnesses = V.map(()=>V.map(()=>0));
    triples.forEach((t,h) => {
      if (!t.some(i => t.filter(j => has(i,j)).length===2)) available |= 1<<h;
      for (let i of t) for (let j of t) for (let k of t)
        if (i!==j && j!==k && has(i,k)) witnesses[i][j] |= 1<<h;
    });
    const required = [];
    for (let [i,j] of pairs) if (!has(i,j) && !has(j,i))
      required.push(witnesses[i][j], witnesses[j][i]);
    if (required.some(mask => !(mask & available))) continue;
    const bad = forbidden.filter(t => (t & available)===t);

    // Split on the first deleted face of the next intact tetrahedron.
    function visit(e, fixed, from) {
      for (let i=from; i<bad.length; i++) {
        const t = bad[i];
        if ((t&e)!==t) continue;
        for (let g=t&~fixed; g; g&=g-1) {
          const bit = g&-g;
          visit(e^bit, fixed | ((bit-1)&t), i+1);
        }
        return;
      }
      for (let g=available&~e; g; g&=g-1) {
        const bit = g&-g;
        if (!bad.some(t => (t&(e|bit))===t)) return;
      }
      if (required.some(mask => !(mask & e))) return;
      stats.records++;
      const proof = certify(e,has);
      out.push([n,d,e,Buffer.from(proof).toString("base64")].join(" "));
    }
    visit(available,0,0);
  }
  console.log(stats);

  function certify(e,has) {
    const Q0 = new Float64Array(n*s).fill(5);
    for (let i of V) for (let j of V) if (has(i,j))
      Q0[i*s+i*n+j] = Q0[i*s+j*n+i] = Q0[j*s+i*n+i] = -4;
    triples.forEach((t,h) => {
      if (e&(1<<h)) for (let i of t) for (let j of t) for (let k of t)
        if (i!==j && j!==k && i!==k) Q0[i*s+j*n+k] = -4;
    });

    // A three-anchor proof can cover a neighbourhood of an exact equality ray.
    for (const [i,j,k] of triples) {
      if (!([i,j,k].every(u => [i,j,k].filter(v => has(u,v)).length===1)
            && Q0[i*s+j*n+k]<0)) continue;
      const M = V.map(a => V.map(b =>
        Q0[i*s+a*n+b]+Q0[j*s+a*n+b]+Q0[k*s+a*n+b]));
      if (M.some((row,u) => row[u]<6 || row.some(z => z< -3))) continue;
      const group = V.map(()=>-1);
      group[i] = 0; group[j] = 1; group[k] = 2;
      function paint(u) {
        if (u===n) return true;
        if (group[u]!==-1) return paint(u+1);
        for (let c=0; c<3; c++) {
          if (group.some((w,v) => w===c && M[u][v]<6)) continue;
          group[u] = c;
          if (paint(u+1)) return true;
          group[u] = -1;
        }
        return false;
      }
      if (paint(0)) return [255,i,j,k,...group];
    }

    const C0 = [];
    for (let [i,j] of pairs) for (let k of V)
      C0.push(Q0[i*s+i*n+k] - 2*Q0[i*s+j*n+k] + Q0[j*s+j*n+k]);
    const X0 = V.flatMap(i => V.map(j => Number(i===j)));
    const lengths = V.map(()=>1), proof = [];
    function search(Q,C,X,h) {
      stats.nodes++;
      if (h>80 || Math.max(...lengths)>100000)
        throw Error("No certificate within search limits");
      for (let i=0; i<C.length; i+=n) {
        let pos = false;
        for (let k=0; k<n; k++) if (C[i+k]>0) { pos=true; break; }
        if (!pos) return proof.push(32+i/n);
      }
      for (let i=0; i<n*s; i+=s) {
        let neg = false;
        for (let k=0; k<s; k++) if (Q[i+k]<0) { neg=true; break; }
        if (!neg && V.every(k=>Q[i+(n+1)*k]>0))
          return proof.push(64+i/s);
      }
      for (let i=0; i<n; i++) {
        let neg = false;
        for (let j=0; j<s && !neg; j++) {
          let q = 0;
          for (let k=0; k<n; k++) q += X[k*n+i]*Q[k*s+j];
          if (q<0) neg=true;
        }
        if (!neg && V.every(k=>V.reduce((sum,a)=>sum+X[a*n+i]*Q[a*s+k*(n+1)],0)>0))
          return proof.push(96+i);
      }

      // Floating-point heuristic only selects which pair to split.
      let best = -1, pick = -1;
      for (let t=0; t<pairs.length; t++) {
        const [i,j] = pairs[t], li = lengths[i], lj = lengths[j];
        let score=0;
        for (let k=0; k<n*s; k+=s) {
          const u=Q[k+i*n+i]*lj*lj, v=Q[k+j*n+j]*li*li, w=Q[k+i*n+j]*li*lj;
          score += Math.abs(u+v-2*w);
        }
        score /= li*li*lj*lj;
        if (score>best) { best=score; pick=t; }
      }
      if (best===0) {
        for (let t=0; t<pairs.length; t++) {
          const [i,j] = pairs[t];
          let score = 0;
          for (let k=0; k<s; k+=n) score += Math.abs(X[k+i]/lengths[i]-X[k+j]/lengths[j]);
          if (score>best) { best=score; pick=t; }
        }
      }
      proof.push(pick);
      const [a,b] = pairs[pick];
      for (let [i,j] of [[b,a],[a,b]]) {
        const Q1=Q.slice(), C1=C.slice(), X1=X.slice();
        for (let k=0; k<C.length; k+=n) C1[k+i]+=C1[k+j];
        for (let k=0; k<s; k+=n) X1[k+i]+=X1[k+j];
        for (let k=0; k<n*s; k+=n) Q1[k+i]+=Q1[k+j];
        for (let k=0; k<n*s; k+=s)
          for (let r=0; r<n; r++) Q1[k+i*n+r]+=Q1[k+j*n+r];
        lengths[i]+=lengths[j];
        search(Q1,C1,X1,h+1);
        lengths[i]-=lengths[j];
      }
    }
    search(Q0,C0,X0,0);
    return proof;
  }
}
