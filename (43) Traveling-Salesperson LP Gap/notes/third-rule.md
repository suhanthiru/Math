# Third-integral binary rule

Replace x by the labelled multigraph 3x. Recursively split every nonsingleton tight set into two tight sets. At every internal node the two groups L,R of exterior edges have size three each. A third bundle K of size three runs between the children. We call this a tripled triangle. At the top choose a root vertex r. Its six edges are the exterior of V minus r. The construction only needs some such hierarchy.

At every corner of this triangle one sees two triples of ports. A neighboring triangle repartitions those six ports into its triples. If they differ, the change exchanges one port of each triple (align the two triples by a two-port overlap). Mark those ports. If the two partitions agree, freely mark one port in each and use the SAME marks in the two triangles. At a leaf, choose marks arbitrarily. At a single corner the pair law below is unchanged by interchanging the two marks, permuting unmarked ports in either bundle, or exchanging whole bundles. This is the only port identification used in the glue.

Encode odd masks over one triple by 0,1,2 for a singleton in odd mode, by the index of the missing port for a pair in even mode and by 3 for the empty mask. At a corner with the mark labelled 0 on both triples, use the following joint counts out of 45 rows.

    S = 6 2 2        P = 1 0 0 1
        2 4 4            0 0 0 2
        2 4 4            0 0 0 2
                         1 2 2 4

No other pairs have mass. Across each bundle its two end marks either agree or differ. Relabel so the mark at corner i on bundle i is 0, and at the other corner is 0 (same) or 1 (different). Number corners by i mod 3, touching bundles i and i+1. By cyclic rotation the different ones are exactly the first k bundles for k in {0,1,2,3}. The tables in cert/third.json encode three simultaneous states, one digit per bundle, first 30 odd, last 15 even. Every corner has the required law after relabelling. All three bundles have odd-set sizes of equal parity. A bundle is nonempty in the multigraph even when its mask is empty. In exactly nine rows its mask is empty, so use two copies of each of its edges in three of those rows. Else use each chosen edge once. A given edge has 10 singleton occurrences, 4 occurrences in pairs and 3 doubles. This is a load of 20 in 45 rows.

Match the rows of a child to the parent bijectively by their six-bit masks. Use the child table only on the newly introduced bundle, since the exterior edges already have actual multiplicities. Every internal bundle connects its two subtrees in every row. The exterior of the top set joins the root. Parity propagates to the singletons. This is a deterministic list of 45 connected spanning even multigraphs of total load 20 per labelled edge. Identifying parallel copies gives exactly 60x, hence 4x/3 on average.
