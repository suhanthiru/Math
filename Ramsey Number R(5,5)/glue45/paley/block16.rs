// This only uses R(3,4)=9. Classes in the extension lists are compared
// by an actual colour-preserving bijection, never by a fingerprint alone.
fn halves()->Vec<Vec<Graph>>{
    let mut seq=vec![vec![Graph::default()]];
    for n in 1..=8{
        let mut next=vec![];
        for g in &seq[n-1]{
            for x in 0..=mask(n-1){
                if x.count_ones()>3||g.clique(x,2)||g.complement().clique(mask(n-1)^x,3){continue}
                let mut v=*g;v.n=n;v.row[n-1]=x;
                for i in Bits(x){v.row[i]|=1<<(n-1)}
                if !next.iter().any(|h|same(h,&v,0)){next.push(v)}
            }
        }
        seq.push(next)
    }
    seq
}
fn order16(groups:&[Graph]){
    let seq=halves();
    assert_eq!(groups.len(),2);
    assert!(!same(&groups[0],&groups[1],0));
    let mut used=[0u64;2];
    // Choose a vertex of degree 8 in some colour. Interchanging the
    // colours locally to orient it blue is undone at every completed leaf.
    for a in &seq[8]{for b in &seq[7]{
        let mut g=Graph{n:16,..Default::default()};
        let t=b.complement();
        g.row[0]=255<<1;
        for i in 0..8{g.row[1+i]=1|(a.row[i]<<1)}
        for i in 0..7{g.row[9+i]=t.row[i]<<9}
        let mut options=vec![];
        for i in 1..=8{
            let mut list=vec![];
            for m in 0..=127u32{
                let d=g.row[i].count_ones()+m.count_ones();
                if !(7..=8).contains(&d)||t.clique(m,3){continue}
                list.push(m<<9)
            }
            options.push(list)
        }
        fn visit(i:usize,g:Graph,opts:&[Vec<u32>],groups:&[Graph],used:&mut [u64;2]){
            if i==9{
                g.ok();let r=g.complement();
                assert!(!g.clique(mask(16),4)&&!r.clique(mask(16),4));
                for q in [g,r]{
                    let j=groups.iter().position(|h|same(&q,h,0)).expect("extra 16-set");
                    used[j]+=1
                }
                return
            }
            let a=mask(i)|(127<<9);
            'row:for &x in &opts[i-1]{
                let mut h=g;h.row[i]|=x;
                for j in Bits(x){h.row[j]|=1<<i}
                for j in 9..16{
                    let d=h.row[j].count_ones() as usize;
                    if d>8||d+8-i<7{continue 'row}
                }
                // Both neighbourhoods now exposed at i must be triangle-free.
                if h.clique(h.row[i]&a,3)||h.complement().clique(a&!h.row[i],3){continue}
                visit(i+1,h,opts,groups,used)
            }
        }
        visit(1,g,&options,groups,&mut used)
    }}
    assert!(used.iter().all(|&c|c>0));
    println!("VERIFIED all order-16 blocks, {} and {} halves, counts {:?}",seq[8].len(),seq[7].len(),used);
}
