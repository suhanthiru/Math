// Test the last functional over a relaxed batch span, then the exact
// remaining spans. For an exterior distinguished pair also test the
// compatibility with changes of basis on repeated second factors.
fn test_one(e:&[M;81],q:Pair,goal:M,w:&[Pair],extra:&[Pair])->bool{
    let mut g=*e;
    let (b,c)=q;
    for j in 0..9{
        put(&mut g,atom(1<<j,c));put(&mut g,atom(b,1<<j));
    }
    let a=reduce_pair(&g,goal);
    if a==0{return true}
    if w.iter().any(|&(x,y)|reduce_pair(&g,a^atom(x,y))==0){return true}
    for &(x,y)in extra{
        let b=reduce_pair(&g,a^atom(x,y));
        if b==0||w.iter().any(|&(u,v)|reduce_pair(&g,b^atom(u,v))==0){return true}
    }
    false
}
fn last(z:&Batch,v:&Input,r:usize,t:usize,r0:&[Pair],r1:&[Pair],ok:u64,c:&mut Counts)->bool{
    let p=(1..8).find(|&p|!parity(p&r)&&!parity(p&t)).unwrap();
    let h=(1..8).find(|&i|parity(i&p)).unwrap();
    c.slots+=ok.count_ones()as u64;
    let mut e=if ok.count_ones()>1{z.piv}else{
        let mut d=[0;81];for &x in &z.fs[ok.trailing_zeros()as usize]{put(&mut d,x);}d
    };
    put(&mut e,v.lt[r]);put(&mut e,v.lt[t]);
    let m=reduce_pair(&e,v.lt[h]);
    let mut eval=|q:Pair,k:&[Pair],l:&[Pair],mut mask:u64|->bool{
        c.tests+=1;
        if !test_one(&e,q,m,k,l){return false}
        c.possible+=1;
        while mask!=0{
            c.strict+=1;
            let idx=mask.trailing_zeros()as usize;mask&=mask-1;
            let mut d=[0;81];
            for &x in &z.fs[idx]{put(&mut d,x);}
            put(&mut d,v.lt[r]);put(&mut d,v.lt[t]);
            if test_one(&d,q,v.lt[h],k,l){
                println!("HIT t {} basis {:?} center {} r {} t {} h {} q {:?} singles {:?} repeat {:?} F {:?} pos {}",v.t,v.v,v.center(p),r,t,h,q,r0,r1,z.fs[idx],idx);
                return true
            }
        }
        false
    };
    // The listed members occur in consecutive pairs of complementary
    // summands. Retaining both is redundant but avoids ordering assumptions.
    for &q in r0{if eval(q,r1,&[],ok){return true}}
    for &q in r1{if eval(q,r0,&[],ok){return true}}
    for &(q,m)in &z.qs{
        if m&ok==0{continue}
        c.exterior+=1;
        if eval(q,r0,r1,m&ok){return true}
    }
    false
}
struct Design{probes:Vec<Vec<[usize;4]>>,boundary:usize,check:usize,depth:usize}
impl Design{
    fn new(boundary:usize,check:usize,depth:usize)->Self{
        assert_eq!(span(&PROBE).len(),64);
        Self{probes:(4..=6).map(Kernel::parts).collect(),boundary,check,depth}
    }
}
fn audit_scan(z:&Batch,r:&[Hit],m:M,ok:u64){
    // Slow independent Gray traversal for every actual 17-dimensional space.
    let mut map=BTreeMap::new();
    for (i,f)in z.fs.iter().enumerate(){
        if ok>>i&1==0{continue}
        let mut x=m;
        for j in 0usize..1<<17{
            if j>0{x^=f[j.trailing_zeros()as usize]}
            if ranktwo(x){*map.entry(x).or_insert(0u64)|=1<<i}
        }
    }
    assert_eq!(map.len(),r.len());
    for s in r{assert_eq!(map[&s.x],s.ok)}
}
fn search(z:&Batch,v:&Input,c:&mut Counts,d:&Design)->bool{
    c.batches+=1;c.bases+=z.fs.len()as u64;c.dimension+=z.basis.len()as u64;
    c.maxdim=c.maxdim.max(z.basis.len());
    let audit=c.batches as usize<=d.check;
    if audit||c.batches<=2{for f in &z.fs{v.audit(f)}}
    let j=if z.basis.len()<=d.boundary{4}else if z.basis.len()<=27{5}else{6};
    let eng=Kernel::new(z,&d.probes[j-4],j);
    let mut root:[Vec<Hit>;8]=std::array::from_fn(|_|vec![]);
    let mut out=vec![];
    for &r in &v.allowed{
        eng.scan(v.lt[r],&mut root[r],u64::MAX,c);
        if audit{audit_scan(z,&root[r],v.lt[r],u64::MAX)}
        c.roots+=root[r].len()as u64;
        for h in &root[r]{c.hash=c.hash.wrapping_mul(0x16951425)^h.ok^(h.x as u64)^((h.x>>64)as u64)}
    }
    if d.depth==1{return false}
    for &r in &v.allowed{
        for &t in &v.allowed{
            if t<=r{continue}
            for &a in &root[r]{for &b in &root[t]{
                let m=a.ok&b.ok;if m==0{continue}
                c.balanced+=1;
                if d.depth>=3&&last(z,v,r,t,&cuts(a.x),&cuts(b.x),m,c){return true}
            }}
        }
        for &a in &root[r]{
            let pts=cuts(a.x);
            for t in 1..8{
                if t>=t^r{continue}
                for j in 0..6{
                    let b=pts[j];
                    let y=v.lt[t]^atom(b.0,b.1);
                    eng.scan(y,&mut out,a.ok,c);
                    if audit&&c.calls<=12{audit_scan(z,&out,y,a.ok)}
                    c.mixed+=out.len()as u64;
                    if d.depth>=3{for &s in &out{
                        if last(z,v,r,t,&[b,pts[j^1]],&cuts(s.x),s.ok,c){return true}
                    }}
                }
            }
        }
    }
    false
}
fn visit(parts:&[Vec<FVariant>],a:&mut FVariant,z:&mut Batch,v:&Input,c:&mut Counts,d:&Design,limit:u64)->bool{
    if parts.is_empty(){
        if !z.add(a){
            assert!(!z.fs.is_empty());
            if search(z,v,c,d){return true}
            if limit!=0&&c.batches>=limit{return true}
            z.clear();assert!(z.add(a))
        }
        return false
    }
    let n=a.atoms.len();let q=a.cand.len();
    for sub in &parts[0]{
        a.atoms.extend_from_slice(&sub.atoms);a.cand.extend_from_slice(&sub.cand);
        if visit(&parts[1..],a,z,v,c,d,limit){return true}
        a.atoms.truncate(n);a.cand.truncate(q)
    }
    false
}
fn run(f:&Full,v:&Input,z:&mut Batch,c:&mut Counts,d:&Design,limit:u64)->bool{
    let groups=decompose(f);
    let mut parts=groups.iter().map(|g|family(f,g)).collect::<Vec<_>>();
    parts.sort_by_key(|p|{
        let n=p.len();let k=p[0].atoms.len();
        if n==1{0}else if n==3&&k==2{5}else if n==28&&k==3{6}else{3}
    });
    let mut a=FVariant{atoms:vec![],cand:vec![]};
    if visit(&parts,&mut a,z,v,c,d,limit){return true}
    if !z.fs.is_empty(){
        if search(z,v,c,d){return true}
        z.clear()
    }
    c.spaces+=1;false
}

