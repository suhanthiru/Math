# Research project — Prove or disprove Turán's tetrahedron conjecture

Act as my computational mathematics research partner. Determine whether the ordinary Turán density of K₄⁽³⁾ is 5/9. The problem asks how dense a 3-uniform hypergraph can be, asymptotically, if no four vertices contain all four possible triples. Prove the universal upper bound 5/9 or construct a family with limiting density strictly greater than 5/9.

## Phase 1 — Establish the frontier

Read Jeong et al.'s exact seven-vertex certificate, Lidický and Volec's numerical work, and Correia's December 16 preprint claim. Check current status and identify which claims have independent verification.

https://arxiv.org/abs/2609.27495v2
https://github.com/taeyool/tetrahedron-turan
https://arxiv.org/abs/2610.33850
https://zenodo.org/records/25262954

## Phase 2 — Reproduce exact baselines

Derive the 5/9 lower bound from the balanced cyclic three-part construction. Check tetrahedron-freeness and density directly. Pin the October certificate version and independently replay a Gram block and a coefficient calculation before running the full verifier. Then reproduce a corresponding part of Correia's certificate, checking the sampling normalization and degree-stationarity terms.

## Phase 3 — Pursue several routes

- Improve the upper bound. Identify which seven-vertex configurations nearly saturate the current certificate. Use targeted flag additions, cutting planes, column generation, or a proved structural equality. Convert any numerical improvement to exact rational Gram factors and verify the universal coefficient bound.
- Prove a structural lemma. Examine equalities or slack in the certificate and test the resulting conjectures against known extremal constructions. Aim to rule out a family above 5/9, prove a stability statement under explicit hypotheses, or obtain a sharp theorem for a defined class of multipart templates.
- Search for a disproof. Start with controlled modifications of the cyclic three-part construction, such as splitting one part and changing allowed triple types. For a finite tetrahedron-free template H with rational vertex weights w summing to one, certify that 6Σ_{ijk∈E(H)}w_iw_jw_k>5/9 and prove that the weighted blow-up stays tetrahedron-free. If the search fails, try to prove the sharp weighted bound for the exact family searched.
- Audit the newest certificate. Independently reconstruct its enumeration or coefficient checking. A Lean replay of a substantive unverified step or a pinpointed mathematical correction would be worth sharing even without a new density bound.

## Phase 4 — Establish what we achieved

A universal upper bound of 5/9 settles the conjecture using the classical lower bound. A certified asymptotic construction above 5/9 disproves it. A smaller universal bound, a new stability lemma, or an exact restricted-family theorem is a standalone contribution. Tie every statement to the hypotheses and certificates that support it.

## Phase 5 — Verify, formalize, and prepare outreach

Start by reproducing the lower bound and one exact certificate component in this session. Challenge each lemma, independently replay exact computations, formalize the central reduction or checker in Lean where feasible, and prepare a publication-quality LaTeX note with pinned data and replay commands. Draft an unsent email to Jeong and coauthors or to Correia, depending on whose result we advance.
