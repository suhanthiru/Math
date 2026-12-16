//! Recheck the black edges of colorable graphs for pairs of deletions.
//! Reads data/tables/cub*.tsv.gz after decompression. Independent of census.rs.
use std::io::{self,BufRead};
const N:usize=22;
const M:usize=33;
#[derive(Clone)]
struct Graph {
    ends:[(usize,usize);M],
    inc:[u64;N],
    n:usize,
}
impl Graph {
    fn parse(s:&str,n:usize)->Self {
        let mut g=Self{n,inc:[0;N],ends:[(0,0);M]};
        let mut t=0;
        let mut m=0;
        let mut bits=s.bytes().skip(1).flat_map(|c|(0..6).rev().map(move |i|(c-63)>>i&1));
        for v in 0..n {
            for u in 0..v {
                if bits.next().unwrap()!=0 {
                    g.ends[m]=(u,v);
                    g.inc[u]|=1<<m;g.inc[v]|=1<<m;m+=1;
                }
                t+=1;
            }
        }
        assert!(n<=N&&3*n==2*m&&s.len()==1+(t+5)/6&&bits.all(|i|i==0));
        assert!(g.inc[..n].iter().all(|bits|bits.count_ones()==3));
        g
    }
    fn ends_mask(&self,i:usize)->u32 {
        let (u,v)=self.ends[i];(1<<u)|(1<<v)
    }
    fn parallel(&self,i:usize,j:usize)->bool {
        let free=((1u32<<self.n)-1)^self.ends_mask(i)^self.ends_mask(j);
        self.matching(i,j,free,(1<<i)|(1<<j))
    }
    fn matching(&self,i:usize,j:usize,free:u32,used:u64)->bool {
        if free!=0 {
            let u=free.trailing_zeros() as usize;
            let mut edges=self.inc[u];
            while edges!=0 {
                let e=edges.trailing_zeros() as usize;
                edges&=edges-1;
                let y=self.ends_mask(e);
                if y&free==y && self.matching(i,j,free^y,used|(1<<e)) {return true;}
            }
            return false;
        }
        let mut todo=(1u32<<self.n)-1;
        while todo!=0 {
            let mut comp=0u32; let mut fringe=todo&todo.wrapping_neg();
            while fringe!=0 {
                let v=fringe.trailing_zeros() as usize;
                comp|=1<<v;
                let d=self.inc[v]&!used;
                for e in [d.trailing_zeros(),(d&(d-1)).trailing_zeros()] {
                    fringe|=self.ends_mask(e as usize);
                }
                fringe&=!comp;
            }
            if comp.count_ones()%2!=0 {return false;}
            let a=(comp&self.ends_mask(i)).count_ones();
            let b=(comp&self.ends_mask(j)).count_ones();
            if a!=b || a==2 {return false;}
            todo^=comp;
        }
        true
    }
    fn feasible(&self,i:usize,j:usize,delete:bool)->bool {
        let mut target=[0u8;N];
        let mut left=(1u64<<(3*self.n/2))-1;
        for (e,c) in [(i,1),(j,2)] {
            let (u,v)=self.ends[e];
            left^=1<<e;
            if !delete {target[u]^=c;target[v]^=c;}
        }
        self.extend(&mut target,left,if delete {0} else {2})
    }
    fn extend(&self,a:&mut [u8;N],left:u64,names:u8)->bool {
        if left==0 {return a.iter().all(|&t|t==0);}
        let mut d=4;let mut i=0;let mut req=0;
        for v in 0..self.n {
            let choices=self.inc[v]&left;
            let n=choices.count_ones();
            if n==0 {
                if a[v]!=0 {return false;}
            } else if n<d {
                d=n;i=choices.trailing_zeros() as usize;req=a[v];
                if d==1 {break;}
            }
        }
        let (u,v)=self.ends[i];
        let rem=left^(1<<i);
        for c in 1..=3.min(names+1) {
            if d==1&&c!=req {continue;}
            if [u,v].iter().any(|&x|match (self.inc[x]&rem).count_ones() {
                0=>a[x]!=c,1=>a[x]==c,_=>false,
            }) {continue;}
            a[u]^=c;a[v]^=c;
            if self.extend(a,rem,names.max(c)) {return true;}
            a[u]^=c;a[v]^=c;
        }
        false
    }
}
fn main(){
    let mut stats=[[0u64;14];N+1];
    let mut paths=[[[0u64;2];N+1];N+1];
    for raw in io::stdin().lock().lines(){
        let line=raw.unwrap();
        let mut cols=line.split('\t');
        let word=cols.next().unwrap();
        let n=(word.as_bytes()[0]-63) as usize;
        let mask=cols.nth(3).unwrap();
        if mask=="-" {continue;}
        let s=&mut stats[n];s[0]+=1;
        let black=((1u64<<(3*n/2))-1)^u64::from_str_radix(mask,16).unwrap();
        if black.count_ones()<2 {continue;}
        s[1]+=1;
        let g=Graph::parse(word,n);
        let mut rel=[0u64;M];
        let mut para=[0u64;M];
        for i in 0..3*n/2{
            if black>>i&1==0 {continue;}
            for j in i+1..3*n/2 {
                if black>>j&1==0 || g.ends_mask(i)&g.ends_mask(j)!=0 {continue;}
                s[2]+=1;
                if !g.feasible(i,j,true){continue;}
                s[3]+=1;
                rel[i]|=1<<j;rel[j]|=1<<i;
                let diff=g.feasible(i,j,false);
                if diff {
                    s[4]+=1;if s[4]<4 {eprintln!("diff {n} {word} {i} {j}");}
                }
                if g.parallel(i,j) {
                    s[9]+=1;para[i]|=1<<j;para[j]|=1<<i;
                    if diff {
                        s[10]+=1;
                        if s[10]<4 {eprintln!("PARALLEL DIFF {n} {word} {i} {j}");}
                    }
                }
                let mut component=g.ends_mask(i);
                for d in 1..=n{
                    if component&g.ends_mask(j)!=0{
                        let group=if para[i]>>j&1==1{1}else{0};
                        paths[n][d][group]+=1;
                        if paths[n][d][group]<3 {eprintln!("connected {n} {word} {i} {j} dist {d} group {group}");}
                        break;
                    }
                    let mut next=component;
                    let mut edges=black;
                    while edges!=0 {
                        let t=edges.trailing_zeros() as usize;edges &= edges-1;
                        let e=g.ends_mask(t);
                        if e&component!=0 {next|=e;}
                    }
                    if next==component{break}
                    component=next;
                }
            }
        }
        let mut adj=false;let mut open=false;
        for i in 0..3*n/2{
            if rel[i]==0 {continue;}
            let deg=rel[i].count_ones() as u64;
            if deg>s[5]{
                s[5]=deg;eprintln!("max {n} {word} {i} {} {deg}",rel[i]);
            }
            adj|=g.inc[..n].iter().any(|x|(x&rel[i]).count_ones()>1);
            for j in 0..3*n/2{
                if rel[i]>>j&1==1 && rel[i]|(1<<i)!=rel[j]|(1<<j) {open=true;}
            }
            s[6]+=1;
            let size=para[i].count_ones() as u64;
            if size>s[11] {s[11]=size;eprintln!("max_par {n} {word} {i} {} {size}",para[i]);}
            if g.inc[..n].iter().any(|x|(x&para[i]).count_ones()>1) {
                s[12]+=1;
                if s[12]<4 {eprintln!("PARALLEL ADJ {n} {word} {i}");}
            }
            if (0..3*n/2).any(|j|para[i]>>j&1==1 && para[i]|(1<<i)!=para[j]|(1<<j)) {s[13]+=1;}
        }
        if adj {s[7]+=1;if s[7]<4 {eprintln!("adj {n} {word}");}}
        if open {s[8]+=1;if s[8]<4 {eprintln!("open {n} {word}");}}
    }
    println!("n,colorable,two_black,disjoint_pairs,deletable_pairs,different_possible,max_partners,with_partner,adjacent_partners,non_clique,parallel,different_parallel,max_parallel,edges_parallel_adj,edges_parallel_open");
    for (n,s) in stats.iter().enumerate().filter(|(_,s)|s[0]>0) {
        print!("{n}");for v in s {print!(",{v}");}println!();
        for d in 1..=n{
            if paths[n][d]!=[0,0]{ eprintln!("paths n={n} d={d} {:?}",paths[n][d]);}
        }
    }
}
