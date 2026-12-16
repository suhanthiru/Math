// 478. Its high cosets have capacity 1. All but one low coset have
// capacity 1. Fix the exceptional multiplicity independently of the high set.
fn line478(q:&Quotient)->Vec<Case>{
    assert_eq!(q.lb,18);assert_eq!(q.points.len(),127);
    let label=q.low();
    let mut norm=vec![];let mut spec=vec![];let mut h=vec![];
    for i in 0..127{
        let cap=18-q.plb[i];if cap==0{continue}
        if cap>1{assert_eq!((cap,label[i],q.pid[i]),(3,1,410));spec.push(i)}
        else if label[i]==1{norm.push(i)}
        else{h.push(i)}
    }
    assert_eq!(spec.len(),1);assert!(norm.len()<=63&&h.len()<=127);
    let p=spec[0];let mut hi=[0u128;127];let mut lo=[0u64;127];
    for (j,&x)in h.iter().enumerate(){hi[x]=1<<j}
    for (j,&x)in norm.iter().enumerate(){lo[x]=1<<j}
    let mut gs=vec![];
    for g in &q.stab{
        assert_eq!(p,g[p]);
        let perm=h.iter().map(|&v|{let x=hi[g[v]];assert_ne!(x,0);x}).collect::<Vec<_>>();
        gs.push(perm);
    }
    let mut rules=vec![];
    let mut adj=vec![(1u128<<h.len())-1;h.len()];
    for f in &q.flats{
        let cap=(18-f.lb)as u32;let v=f.pts.contains(&p)as u32;
        let mut x=0;let mut y=0;
        for &i in &f.pts{x|=hi[i];y|=lo[i]}
        if x.count_ones()+y.count_ones()+3*v<=cap{continue}
        rules.push((x,y,v,cap));
        if cap==1{
            let mut z=x;while z!=0{adj[z.trailing_zeros()as usize]&=!x;z&=z-1}
        }
    }
    let mut stack=vec![(0u128,(1u128<<h.len())-1)];
    let mut keys=vec![];
    'next:while let Some((s,mut avail))=stack.pop(){
        while avail!=0{
            let i=avail.trailing_zeros()as usize;avail&=avail-1;
            stack.push((s|1<<i,avail&adj[i]))
        }
        let mut stab=vec![];
        for (j,g)in gs.iter().enumerate(){
            let mut t=s;let mut r=0;
            while t!=0{r|=g[t.trailing_zeros()as usize];t&=t-1}
            if r<s{continue 'next}
            if r==s{stab.push(j)}
        }
        'copies:for d in 0..=3u32{
            let mut live=(1u64<<norm.len())-1;
            let mut guards=vec![];
            for &(m,b,w,c)in &rules{
                let used=(m&s).count_ones()+w*d;
                if used>c{continue 'copies}
                if used==c{live&=!b}
                else if c-used<b.count_ones(){guards.push((b,c-used))}
            }
            let wt=d+s.count_ones();
            if wt>18||live.count_ones()+wt<18{continue}
            let size=(18-wt)as usize;
            let low=bits(live).map(|i|norm[i]).collect::<Vec<_>>();
            let mut fixed=vec![p;d as usize];let mut t=s;
            while t!=0{fixed.push(h[t.trailing_zeros()as usize]);t&=t-1}
            let mut rows=HashMap::new();
            for (b,c) in guards{
                if c+(live&!b).count_ones()<(size as u32){continue 'copies}
                if c>=(size as u32)||c>=(live&b).count_ones(){continue}
                let y=bits(live).enumerate().fold(0u64,|x,(i,j)|x|((b>>j&1)<<i));
                let v=rows.entry(y).or_insert(c);*v=c.min(*v)
            }
            let mut guards:Vec<_>=rows.into_iter().collect();
            guards.sort_unstable_by_key(|&(v,c)|(100000*c/v.count_ones(),c,v));
            let mut group:Vec<Vec<u64>>=stab.iter().map(|&j|{
                let g=&q.stab[j];
                low.iter().map(|&v|1u64<<low.iter().position(|&x|x==g[v]).unwrap()).collect()
            }).collect();
            group.sort_unstable();group.dedup();
            keys.push(((s,d),Case{key:0,fixed,low,size,guards,group}))
        }
    }
    keys.sort_unstable_by_key(|v|v.0);
    keys.into_iter().enumerate().map(|(i,(_,mut c))|{c.key=i as u64;c}).collect()
}
