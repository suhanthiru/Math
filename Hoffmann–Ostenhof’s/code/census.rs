//! Exact cubics census. No external crates. rustc --edition=2021 -O code/census.rs
//! Graph6 edge order: increasing larger endpoint, then increasing smaller endpoint.
//! For each input, solve on the *original* graph with a specified zero or none.
//! In --check mode, also solve the independently suppressed coloring problem.
//! In --witness mode, write the first flow for each successful deletion too.
use std::env;
use std::io::{self, BufRead, Write};

const N: usize = 62;
const M: usize = N * 3 / 2;
type Edge = (usize, usize);
struct Graph {
    n: usize,
    es: Vec<Edge>,
    inc: [u128; N],
    nbr: [u64; N],
}
fn bititer(mut x: u128) -> impl Iterator<Item=usize> {
    std::iter::from_fn(move || if x==0 {None} else {
        let i=x.trailing_zeros() as usize; x&=x-1; Some(i)
    })
}
impl Graph {
    fn parse(line: &str) -> Self {
        let s=line.as_bytes();
        assert!(s.iter().all(|a| (63..=126).contains(a)));
        let n=(s[0]-63) as usize;
        assert!((4..=N).contains(&n) && n%2==0);
        let bits=n*(n-1)/2;
        assert_eq!(s.len(),1+bits.div_ceil(6));
        let mut g=Self{n,es:vec![],inc:[0;N],nbr:[0;N]};
        let mut i=0;
        for v in 1..n { for u in 0..v {
            if (s[1+i/6]-63) >> (5-i%6) & 1 !=0 {
                let mask=1u128<<g.es.len();
                g.inc[u]|=mask; g.inc[v]|=mask;
                g.nbr[u]|=1<<v; g.nbr[v]|=1<<u;
                g.es.push((u,v));
            }
            i+=1;
        }}
        for k in i..(s.len()-1)*6 {assert_eq!((s[1+k/6]-63) >> (5-k%6) & 1,0);}
        assert!(g.inc[..n].iter().all(|m|m.count_ones()==3));
        g
    }
    fn bipartite(&self) -> bool {
        let mut sides=[1u64,0];
        let mut queue=1u64;
        let mut bip=true;
        while queue!=0 {
            let v=queue.trailing_zeros() as usize;
            queue&=queue-1;
            let t=((sides[1]>>v)&1) as usize;
            let ns=self.nbr[v];
            if ns & sides[t]!=0 {bip=false;}
            let new=ns & !(sides[0]|sides[1]);
            sides[1-t]|=new;
            queue|=new;
        }
        assert_eq!((sides[0]|sides[1]).count_ones() as usize,self.n);
        bip
    }
    fn girth(&self) -> usize {
        let mut best=self.n+1;
        for v in 0..self.n {
            let mut frontier=1u64<<v;
            let mut seen=frontier;
            let mut d=0;
            while frontier!=0 && 2*d+1<best {
                let mut next=0;
                while frontier!=0 {
                    let u=frontier.trailing_zeros() as usize;
                    frontier&=frontier-1;
                    let ns=self.nbr[u];
                    if ns & frontier !=0 {best=best.min(2*d+1);}
                    if ns & next !=0 {best=best.min(2*d+2);}
                    next|=ns & !seen;
                }
                d+=1;
                seen|=next; frontier=next;
            }
            if best==3 {break;}
        }
        best
    }
    fn verify(&self,f:&[u8;M],hole:Option<usize>) {
        let mut sum=[0u8;N];
        for (i,&(u,v)) in self.es.iter().enumerate() {
            assert!(f[i]<4);
            assert_eq!(f[i]==0,Some(i)==hole);
            sum[u]^=f[i];sum[v]^=f[i];
        }
        assert_eq!(sum,[0;N]);
    }
    fn solve(&self,hole:Option<usize>) -> Option<[u8;M]> {
        let mut f=[0;M];
        let mut left=(1u128<<self.es.len())-1;
        let mut two=0;
        if let Some(i)=hole {
            left^=1<<i;
            let (u,v)=self.es[i];two=(1u64<<u)|(1u64<<v);
        }
        if self.search(&mut [0;N],&mut f,left,0,two,0) {
            self.verify(&f,hole);
            Some(f)
        } else {None}
    }
    // a[v] is the XOR already assigned at v. one and two are vertex sets
    // classified by the number of still-unassigned incident edges.
    fn search(&self,a:&mut [u8;N],f:&mut [u8;M],left:u128,one:u64,two:u64,used:u8) -> bool {
        if left==0 {return true;}
        let choices=if one!=0 {one} else {two};
        let i=if choices==0 {left.trailing_zeros() as usize} else {
            (self.inc[choices.trailing_zeros() as usize]&left).trailing_zeros() as usize
        };
        let (u,v)=self.es[i];
        let ends=(1u64<<u)|(1u64<<v);
        let newone=(one & !ends) | (two & ends);
        let newtwo=(two & !ends) | (ends & !(one|two));
        // The nonzero group elements have full S3 symmetry. Only try
        // the next unused name in addition to all previously used names.
        let top=(used+1).min(3);
        let (lo,hi)=if one!=0 {
            let x=a[one.trailing_zeros() as usize];
            if x==0 || x>top {return false;}
            (x,x)
        } else {(1,top)};
        for c in lo..=hi {
            // Degree zero demands equality, degree one demands inequality.
            if (one>>u & 1 !=0 && a[u]!=c) || (one>>v & 1 !=0 && a[v]!=c)
              || (two>>u & 1 !=0 && a[u]==c) || (two>>v & 1 !=0 && a[v]==c) {continue;}
            a[u]^=c;a[v]^=c;f[i]=c;
            if self.search(a,f,left^(1<<i),newone,newtwo,used.max(c)) {return true;}
            a[u]^=c;a[v]^=c;
        }
        false
    }
    // Independent solver. Splice the actual two-valent vertices in a list
    // of edges. Then edge-color with three ordinary names, using only
    // incidence conflicts. No XOR or flow propagation here.
    fn color(&self,hole:Option<usize>) -> bool {
        let mut edges=self.es.clone();
        if let Some(i)=hole {
            let (u,v)=edges.swap_remove(i);
            for x in [u,v] {
                let mut ys=Vec::new();
                edges.retain(|&(a,b)| {
                    if a==x {ys.push(b);false}
                    else if b==x {ys.push(a);false}
                    else {true}
                });
                assert_eq!(ys.len(),2);
                if ys[0]==ys[1] {return false;}
                edges.push((ys[0],ys[1]));
            }
        }
        let mut adj=[0u128;M];
        for (i,&(u,v)) in edges.iter().enumerate() {
            for (j,&(a,b)) in edges[..i].iter().enumerate() {
                if u==a || u==b || v==a || v==b {
                    adj[i]|=1<<j;adj[j]|=1<<i;
                }
            }
        }
        fn extend(adj:&[u128;M],todo:u128,ban:[u128;3]) -> bool {
            if todo==0 {return true;}
            let [a,b,c]=ban;
            if a&b&c&todo!=0 {return false;}
            let forced=todo & ((a&b)|(b&c)|(c&a));
            let near=todo & (a|b|c);
            let i=if forced!=0 {forced} else if near!=0 {near} else {todo};
            let j=i.trailing_zeros() as usize;
            for k in 0..3 {
                if ban[k]>>j&1!=0 {continue;}
                let mut next=ban;
                next[k]|=adj[j];
                if extend(adj,todo^(1<<j),next) {return true;}
                if ban[k]==0 {break;}
            }
            false
        }
        extend(&adj,(1u128<<edges.len())-1,[0;3])
    }
    // A failed union means this color class contains a circuit.
    fn cyclic(&self,set:u128) -> bool {
        let mut c=[0;N];
        for (i,v) in c.iter_mut().enumerate() {*v=i;}
        for i in bititer(set) {
            let (u,v)=self.es[i];
            let (x,y)=(c[u],c[v]);
            if x==y {return true;}
            for j in &mut c[..self.n] {if *j==x {*j=y;}}
        }
        false
    }
}
fn digits(x:&[u8]) -> String {x.iter().map(|&y|(b'0'+y) as char).collect()}
fn main() {
    let args:Vec<_>=env::args().skip(1).collect();
    let check=args.iter().any(|x|x=="--check");
    let witness=args.iter().any(|x|x=="--witness");
    assert!(args.iter().all(|x|x=="--check"||x=="--witness"));
    let mut out=io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let g=Graph::parse(&line);
        let b=g.bipartite() as u8;
        let d=g.girth();
        let m=g.es.len();
        let base=g.solve(None);
        if check {assert_eq!(base.is_some(),g.color(None),"{line}");}
        if let Some(f)=base {
            let mut white=0u128;
            let mut extra=String::new();
            for j in 0..m {
                let test=g.solve(Some(j));
                if check {assert_eq!(test.is_some(),g.color(Some(j)),"{line} edge {j}");}
                if let Some(x)=test {
                    white|=1<<j;
                    if witness {extra.push('\t');extra.push_str(&digits(&x[..m]));}
                }
            }
            let wc=g.cyclic(white) as u8;
            let bc=g.cyclic(((1<<m)-1)^white) as u8;
            writeln!(out,"{line}\t{b}\t{d}\t{}\t{white:x}\t{wc}\t{bc}{extra}",digits(&f[..m])).unwrap();
        } else {
            writeln!(out,"{line}\t{b}\t{d}\t-\t-\t-\t-").unwrap();
        }
    }
}
