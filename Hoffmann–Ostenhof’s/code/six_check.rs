//! Independent cyclic cut check for the assembled graphs. A hypothetical
//! cut of at most five edges misses at least one of six disjoint trees on
//! four vertices. A connected four-set across the cut must then have fewer
//! than six edge-disjoint paths to that tree. We test all such pairs.
//! Input lines: tag, n, then endpoints of the 3n/2 edges. No crates.
use std::io::{self,BufRead};
use std::collections::BTreeSet;
type Quad=[usize;4];
type Inc=(usize,usize); // neighboring vertex, outgoing dart number
fn four_sets(adj:&[Vec<Inc>])->BTreeSet<Quad>{
    let mut sets=BTreeSet::new();
    for (u,l) in adj.iter().enumerate(){
        let mut a=[u,l[0].0,l[1].0,l[2].0];
        a.sort_unstable();sets.insert(a);
        for &(v,_) in l{
            if u>=v {continue}
            for &(x,_) in l{
                if x==v {continue}
                for &(y,_) in &adj[v]{
                    if y==u||y==x{continue}
                    let mut a=[x,u,v,y];a.sort_unstable();sets.insert(a);
                }
            }
        }
    }
    sets
}
struct Search{
    adj:Vec<Vec<Inc>>,cap:Vec<u8>,prev:Vec<Inc>,seen:Vec<u32>,tick:u32,
    queue:Vec<usize>,target:Vec<bool>,changed:Vec<usize>
}
impl Search{
    fn new(adj:Vec<Vec<Inc>>)->Self{
        let n=adj.len();
        Self{adj,cap:vec![1;3*n],prev:vec![(0,0);n],seen:vec![0;n],tick:0,
             queue:Vec::with_capacity(n),target:vec![false;n],changed:Vec::new()}
    }
    fn augment(&mut self,s:&Quad)->bool{
        self.tick=self.tick.checked_add(1).unwrap();
        self.queue.clear();
        for &x in s{
            self.seen[x]=self.tick;self.prev[x]=(x,usize::MAX);
            self.queue.push(x);
        }
        let mut i=0;
        while i<self.queue.len(){
            let v=self.queue[i];i+=1;
            for &(w,a) in &self.adj[v]{
                if self.seen[w]==self.tick||self.cap[a]==0{continue}
                self.seen[w]=self.tick;self.prev[w]=(v,a);
                if self.target[w]{
                    let mut x=w;
                    while self.prev[x].1!=usize::MAX{
                        let (u,h)=self.prev[x];self.cap[h]-=1;self.cap[h^1]+=1;
                        self.changed.push(h);x=u;
                    }
                    return true
                }
                self.queue.push(w);
            }
        }
        false
    }
    fn check(&mut self,s:&Quad){
        for k in 0..6{
            assert!(self.augment(s),"found cut {k} at {s:?}, reachable {:?}",self.queue)
        }
        for a in self.changed.drain(..){self.cap[a]=1;self.cap[a^1]=1;}
    }
}
fn main(){
    println!("example,n,connected_fours,pairs_tested");
    for l in io::stdin().lock().lines(){
        let line=l.unwrap();let mut s=line.split_whitespace();
        let tag=s.next().unwrap();let n:usize=s.next().unwrap().parse().unwrap();
        let mut adj=vec![vec![];n];
        for i in 0..3*n/2{
            let u:usize=s.next().unwrap().parse().unwrap();let v:usize=s.next().unwrap().parse().unwrap();
            assert!(u!=v&&u<n&&v<n&&adj[u].iter().all(|&(w,_):&Inc|w!=v));
            adj[u].push((v,2*i));adj[v].push((u,2*i+1));
        }
        assert!(s.next().is_none()&&adj.iter().all(|a|a.len()==3));
        let sets=four_sets(&adj);
        assert_eq!(sets.len(),7*n);
        let mut occupied=vec![false;n];let mut tests=0;let mut roots=0;
        let mut run=Search::new(adj);
        for r in &sets{
            if r.iter().any(|&x|occupied[x]){continue}
            for &x in r{occupied[x]=true;run.target[x]=true;}
            for q in &sets{
                if q.iter().any(|&x|run.target[x]){continue}
                run.check(q);tests+=1;
            }
            for &x in r{run.target[x]=false;}
            roots+=1;
            if roots==6{break}
        }
        assert_eq!(roots,6);
        println!("{tag},{n},{},{tests}",sets.len());
    }
}
