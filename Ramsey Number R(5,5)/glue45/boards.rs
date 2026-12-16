use super::*;
#[derive(Default)]
pub struct Proofs{
    // For each forbidden join, name the ordered-rooted half-graphs.
    groups:HashMap<(usize,u64),Vec<(u32,Graph)>>,
    next:u32,
    incompatible:HashSet<(u32,u32)>,
    pub min_size:usize,
}
impl Proofs{
    pub fn lookup(&self,g:&Graph,m:usize)->Option<u32>{
        let list=self.groups.get(&(m,invariant(g,m)))?;
        list.iter().find(|(_,b)|same(g,b,m)).map(|x|x.0)
    }
    fn add(&mut self,g:Graph,m:usize)->u32{
        if let Some(k)=self.lookup(&g,m){return k;}
        self.next+=1;
        self.groups.entry((m,invariant(&g,m))).or_default().push((self.next,g));self.next
    }
    pub fn forbids(&self,x:u32,y:u32)->bool{
        self.incompatible.contains(&(x.min(y),x.max(y)))
    }
}

// Each row rules out a simultaneous assignment of its variables to one colour.
#[derive(Clone,Copy)]
struct Event{colour:i8,size:u8,vars:[u8;6]}
// Directly scan all 4-sets and all 5-sets. Vertex order is X, shared, Y.
// Skip sets lying in just one half (dropping a clause is always safe).
fn reconstruct(a:&Graph,b:&Graph,m:usize)->Vec<Event>{
    let x=a.n-m;let y=b.n-m;let n=x+m+y;
    let mut events=Vec::new();
    let mut fixed=[0u32;24];
    // fixed is the RED adjacency matrix with crossing pairs absent.
    for i in 0..a.n{
        let j=(i+x)%a.n;
        for k in Bits(a.row[i]){fixed[j]|=1<<((k+x)%a.n);}
    }
    for i in 0..b.n{
        if i<m{assert_eq!(b.row[i]&mask(m),a.row[i]&mask(m));}
        fixed[i+x]|=b.row[i]<<x;
    }
    let left=mask(x);let right=mask(y)<<(x+m);
    for width in [4,5]{
        let colour=if width==4{1}else{0};
        let mut incompatible=[0u32;24];
        for i in 0..n{
            let mut known=mask(n)^(1<<i);
            if i<x{known&=!right;}
            if i>=x+m{known&=!left;}
            incompatible[i]=known & if colour==1{!fixed[i]}else{fixed[i]};
        }
        let mut s=mask(width);
        while s<(1<<n){
            let set=s;
            let low=s & s.wrapping_neg();
            let pivot=s+low;
            s=pivot | (((pivot^s)>>2)>>low.trailing_zeros());
            if set&left==0 || set&right==0{continue;}
            if Bits(set).any(|i|incompatible[i]&set!=0){continue;}
            let mut row=Event{colour,size:0,vars:[0;6]};
            for j in Bits((set&right)>>(x+m)){
                for i in Bits(set&left){
                    row.vars[row.size as usize]=(i*y+j) as u8;row.size+=1;
                }
            }
            events.push(row);
        }
    }
    events.sort_unstable_by_key(|e|e.size);
    events
}
// Full clause scans at each leaf start only with assignments on that path.
// No solver watches, learned clauses, or solver-selected forced bits are used.
fn contradiction(rows:&[Event],mut val:[i8;144])->bool{
    loop {
        let mut progress=false;
        'events:for row in rows{
            let mut free=None;
            for &v in &row.vars[..row.size as usize]{
                let b=val[v as usize];
                if b<0{
                    if free.is_some(){continue 'events;}
                    free=Some(v as usize);
                }else if b!=row.colour{continue 'events;}
            }
            if let Some(v)=free {val[v]=1-row.colour;progress=true;}
            else{return true;}
        }
        if !progress{return false;}
    }
}
fn walk(rows:&[Event],s:&mut &[u8],path:&mut [i8;144],vars:usize){
    let (&byte,rest)=s.split_first().expect("missing branch");
    *s=rest;
    if byte==255{
        assert!(contradiction(rows,*path),"leaf is not a unit conflict");
    }else{
        let i=byte as usize;
        assert!(i<vars && path[i]==-1,"bad split");
        path[i]=0;
        walk(rows,s,path,vars);
        path[i]=1;
        walk(rows,s,path,vars);
        path[i]=-1;
    }
}
fn check_line(line:&str)->(usize,Graph,Graph,usize){
    let mut words=line.split_ascii_whitespace();
    let mut num=||words.next().unwrap().parse::<usize>().unwrap();
    let m=num();let x=num();let y=num();
    assert!(m<=6 && x>0 && x<=17 && y>0 && y<=17 && x+m+y<=24);
    let mut a=Graph{n:m+x,..Default::default()};
    let mut b=Graph{n:m+y,..Default::default()};
    for g in [&mut a,&mut b]{
        for i in 0..g.n{g.row[i]=u32::try_from(num()).unwrap();}
        g.ok();
    }
    let code=words.next().unwrap();assert!(words.next().is_none());
    assert!(code.is_ascii() && code.len()%2==0);
    let data:Vec<u8>=(0..code.len()).step_by(2).map(|i|u8::from_str_radix(&code[i..i+2],16).unwrap()).collect();
    let mut rest=data.as_slice();
    let rows=reconstruct(&a,&b,m);
    walk(&rows,&mut rest,&mut [-1;144],x*y);
    assert!(rest.is_empty(),"extra proof bytes");
    (m,a,b,data.len())
}
pub fn read(path:&str,start:&Instant)->Proofs{
    let s=fs::read_to_string(path).unwrap();
    let mut proofs=Proofs{min_size:25,..Default::default()};
    let mut cnt=0;let mut total=0;let mut mx=0;
    let mut stats=BTreeMap::new();
    let mut cache=HashMap::new();
    let threads=std::env::var("THREADS").map_or(4,|t|t.parse::<usize>().unwrap());
    assert!(threads>0);
    let lines:Vec<_>=s.lines().collect();
    for batch in lines.chunks(16384){
        let checked=std::thread::scope(|s|{
            let mut handles=vec![];
            for i in 0..threads.min(batch.len()){
                handles.push(s.spawn(move||batch.iter().skip(i).step_by(threads)
                    .map(|&line|check_line(line)).collect::<Vec<_>>()));
            }
            let mut out=vec![];
            for h in handles{out.extend(h.join().unwrap());}
            out
        });
        assert_eq!(batch.len(),checked.len());
        for (m,a,b,len) in checked{
            let n=a.n+b.n-m;
            cnt+=1;total+=len;mx=mx.max(len);
            *stats.entry((m,n)).or_insert(0usize)+=1;
            proofs.min_size=proofs.min_size.min(n);
            // Store all reorderings of the common vertices, but the same
            // permutation must act in both halves.
            for p in cache.entry(m).or_insert_with(||permutations(m)).iter(){
                let order=|n:usize|p[..m].iter().copied().chain(m..n).collect::<Vec<_>>();
                let i=proofs.add(a.sub(&order(a.n)),m);
                let j=proofs.add(b.sub(&order(b.n)),m);
                proofs.incompatible.insert((i.min(j),i.max(j)));
            }
            }
        println!("Verified {cnt} local trees, {:.2?}",start.elapsed());
    }
    assert_eq!(cnt,lines.len());
    println!("Checked {cnt} trees, {total} nodes, max {mx}, {} ordered-rooted sides. {:.2?}",proofs.next,start.elapsed());
    println!("(Shared order, total order) => trees: {stats:?}");
    proofs
}
