include!("local17.rs");
struct Cover<'a>{
    tab:&'a Table,g:&'a Graph,assignment:[u32;7],stats:[u64;8],
}
impl Cover<'_>{
    fn walk(&mut self,left:u32,domains:&[Vec<u64>]){
        self.stats[self.g.n-left.count_ones() as usize]+=1;
        if left==0{panic!("extension found {:?}",self.assignment)}
        let g=self.g;let t=self.tab;
        let i=Bits(left).min_by_key(|&j|(domains[j].iter().map(|x|x.count_ones()).sum::<u32>(),7-g.row[j].count_ones())).unwrap();
        let rest=left^(1<<i);
        let earlier=mask(g.n)^left;
        let mut child:Vec<_>=(0..g.n).map(|j|if rest>>j&1!=0{vec![0;t.stride]}else{vec![]}).collect();
        for (s,&part) in domains[i].iter().enumerate(){
            let mut avail=part;
            'choices:while avail!=0{
                let id=s*64+avail.trailing_zeros() as usize;
                avail&=avail-1;let x=t.row[id];self.assignment[i]=x;
                for j in Bits(rest){
                    let c=usize::from(g.adj(i,j));
                    let pair=&t.compatible[c][id*t.stride..][..t.stride];
                    for h in 0..t.stride{child[j][h]=domains[j][h]&pair[h]}
                    for k in Bits(earlier){
                        if g.adj(i,k)!=g.adj(i,j)||g.adj(j,k)!=g.adj(i,j){continue}
                        let y=self.assignment[k];
                        let a=if c==0{x&y}else{mask(17)^(x|y)};
                        let keep=&t.triple[c][a as usize];assert_eq!(keep.len(),t.stride);
                        for h in 0..t.stride{child[j][h]&=keep[h]}
                    }
                    if child[j].iter().all(|x|*x==0){continue 'choices}
                }
                self.walk(rest,&child)
            }
        }
    }
}

fn g6(g:&Graph)->String{
    let mut s=String::new();s.push((63+g.n as u8) as char);
    let mut v=0;let mut len=0;
    for j in 0..g.n{for i in 0..j{
        v=(v<<1)+u8::from(g.adj(i,j));len+=1;
        if len==6{s.push((63+v) as char);v=0;len=0}
    }}
    if len>0{s.push((63+(v<<(6-len))) as char)}
    s
}
fn certify(p:&Graph,t:&Table){
    let text=std::fs::read_to_string("all.cert").unwrap();
    let exp=std::fs::read_to_string("all.g6").unwrap();
    let mut graphs=exp.lines();
    let mut good=BTreeSet::new();let mut bad=BTreeSet::new();
    for r in text.lines(){
        let mut tokens=r.split_whitespace();
        let answer=tokens.next().unwrap();
        let n:usize=tokens.next().unwrap().parse().unwrap();
        let w:u32=tokens.next().unwrap().parse().unwrap();
        assert!((1..=7).contains(&n));
        let h=small(n,w);
        assert!(!h.clique(mask(n),5)&&!h.complement().clique(mask(n),4));
        assert!(permutations(n).iter().all(|q|encoded(&h,&q[..n])>=w),"not least");
        if answer=="Y"{
            let vals:Vec<u32>=tokens.map(|x|x.parse().unwrap()).collect();
            let g=full(p,&h,&vals);
            assert_eq!(graphs.next(),Some(g6(&g).as_str()),"graph6 mismatch");
            assert!(good.insert((n,w)),"duplicate witness");
        }else{
            assert_eq!(answer,"N");assert_eq!(tokens.next(),None);

            
            
            assert!(bad.insert((n,w)),"duplicate rejection");
            
        }
    }
    assert_eq!(graphs.next(),None);
    let mut canonical=vec![vec![0u32]];
    for n in 1..=7{
        let count=1usize<<(n*(n-1)/2);
        let mut kind=vec![u32::MAX;count];
        let orders=permutations(n);
        let mut stats=[0;4];
        for w in 0..count as u32{
            if kind[w as usize]!=u32::MAX{continue}
            let h=small(n,w);
            for perm in &orders{kind[encoded(&h,&perm[..n]) as usize]=w}
            if h.clique(mask(n),5)||h.complement().clique(mask(n),4){continue}
            let mut obstruction=false;
            for s in 1..mask(n){
                let k=s.count_ones() as usize;
                let id=encoded(&h,&Bits(s).collect::<Vec<_>>());
                if bad.contains(&(k,canonical[k][id as usize])){obstruction=true;break}
            }
            let y=good.contains(&(n,w));let z=bad.contains(&(n,w));
            assert_eq!(u32::from(y)+u32::from(z)+u32::from(obstruction),1,"coverage at n={} word={}",n,w);
            stats[0]+=1;stats[1]+=u32::from(y);stats[2]+=u32::from(z);stats[3]+=u32::from(obstruction)
        }
        assert!(kind.iter().all(|&x|x!=u32::MAX));
        println!("order {} classes, witnesses, direct exclusions, inherited exclusions {:?}",n,stats);
        canonical.push(kind)
    }
    assert_eq!((good.len(),bad.len()),(91,41));
    let jobs:Vec<_>=bad.into_iter().collect();
    let threads=std::env::var("THREADS").map_or(4,|t|t.parse::<usize>().unwrap());
    assert!(threads>0);
    let idx=std::sync::atomic::AtomicUsize::new(0);
    let nchecked=std::thread::scope(|s|{
        let mut hs=vec![];
        for _ in 0..threads{
            hs.push(s.spawn(||{
                let mut count=0;
                loop{
                    let k=idx.fetch_add(1,std::sync::atomic::Ordering::Relaxed);
                    if k>=jobs.len(){break}
                    let (n,w)=jobs[k];let h=small(n,w);
                    let now=Instant::now();let mut proof=Cover{tab:t,g:&h,assignment:[0;7],stats:[0;8]};
                    let d=t.domains(&h,true);
                    proof.walk(mask(n),&d);count+=1;
                    println!("excluded n={} word={} nodes {:?} {:?}",n,w,proof.stats,now.elapsed());
                }count
            }))
        }hs.into_iter().map(|h|h.join().unwrap()).sum::<usize>()
    });
    assert_eq!(nchecked,jobs.len());
    println!("VERIFIED all seven residual orders, 91 witnesses, 41 minimal obstructions");
}
fn main(){
    let start=Instant::now();
    let p=paley();check_cubics();unique(&p);
    let t=Table::new(&p);
    println!("setup {:?}",start.elapsed());
    certify(&p,&t)
}
