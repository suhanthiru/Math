include!("partial.rs");

type Masks=[u32;6];
type Key=(Masks,Masks);
fn primary(g:&Graph,s:Masks)->Masks{
    let z=(0..g.n).max_by_key(|&i|g.row[i].count_ones()).unwrap();
    let mut best=s;
    for a in 1..=8{for b in 0..17{
        let q=permute(s[z],a,b);
        if q>best[z]{continue}
        let t=s.map(|x|permute(x,a,b));
        if (q,t)<(best[z],best){best=t}
    }}
    best
}
fn key(a:Masks,b:Masks)->Key{if a<=b{(a,b)}else{(b,a)}}
fn complete_side(p:&Graph,g:&Graph,s:&Masks)->Graph{
    assert!(s[g.n..].iter().all(|&v|v==mask(17)));
    let v=full(p,g,&s[..g.n]).complement();
    let order=(17..17+g.n).chain(0..17).collect::<Vec<_>>();
    let h=v.sub(&order);h.ok();h
}

fn parse_cross(p:&Graph,g:&Graph,line:&str)->(Masks,Masks,usize){
    let mut tokens=line.split_ascii_whitespace();
    let mut read=||std::array::from_fn(|_|tokens.next().unwrap().parse::<u32>().unwrap());
    let a=read();let b=read();
    let r=Rectangle::new(&complete_side(p,g,&a),&complete_side(p,g,&b),g.n,false);
    let n=r.verify(tokens.next().unwrap());
    assert!(tokens.next().is_none());
    (a,b,n)
}
fn read_cross(p:&Graph,g:&Graph,file:&str)->HashSet<Key>{
    let mut proofs=HashSet::new();
    let mut size=0;let mut longest=0;
    let mut rep=HashMap::new();
    let mut canonicalize=|s:Masks|*rep.entry(s).or_insert_with(||primary(g,s));
    let data=fs::read_to_string(file).unwrap();
    let lines:Vec<_>=data.lines().collect();
    let threads=std::env::var("THREADS").map_or(4,|t|t.parse::<usize>().unwrap());
    assert!(threads>0);
    let group:Vec<_>=permutations(g.n).into_iter().filter(|o|
        (0..g.n).all(|i|(0..g.n).all(|j|g.adj(i,j)==g.adj(o[i],o[j])))).collect();
    let mut seen=HashSet::new();
    let mut nlines=0;
    for batch in lines.chunks(2048){
        let checked=std::thread::scope(|s|{
            let mut hs=vec![];
            for k in 0..threads.min(batch.len()){
                hs.push(s.spawn(move||batch.iter().skip(k).step_by(threads)
                    .map(|&line|parse_cross(p,g,line)).collect::<Vec<_>>()));
            }
            let mut out=vec![];
            for h in hs{out.extend(h.join().unwrap())}
            out
        });
        assert_eq!(checked.len(),batch.len());
        for (a,b,n) in checked{
            assert!(seen.insert(key(canonicalize(a),canonicalize(b))),"duplicate whole proof");
            for q in &group{
                let rename=|x:Masks|std::array::from_fn(|i|x[q[i]]);
                proofs.insert(key(canonicalize(rename(a)),canonicalize(rename(b))));
            }
            nlines+=1;size+=n;longest=longest.max(n)
        }
        println!("Verified {} whole trees, {} nodes",nlines,size);
    }
    assert_eq!(nlines,lines.len());
    println!("VERIFIED {} whole trees, {} nodes, max {}, cover {} pairs by simultaneous relabelling",nlines,size,longest,proofs.len());
    proofs
}
