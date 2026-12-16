//! Second exact rotation verifier for once-contracted cubic inputs.
//! Independent decomposition into forced signs + rollback on paths of darts.
//! Input per line: graph6 and a hexadecimal mask of marked edges (omit = all).
use std::io::{self, BufRead};

const K:usize=42;
const LIM:usize=128;
const FULL:usize=usize::MAX;

#[derive(Clone)]
struct Links {
    first:[usize;LIM], // at last dart
    last:[usize;LIM],  // at first dart
    vertices:[u64;LIM], // tails, indexed by first dart
    touch:[u128;LIM], // other paths on reverse sides
    changes:[(usize,usize);LIM],
    depth:usize,
    components:usize,
    face_bound:usize,
}
impl Links {
    fn init(rev:&[usize],n:usize)->Self {
        let mut tab=Self{
            first:std::array::from_fn(|i| i),
            last:std::array::from_fn(|i| i),
            vertices:[0;LIM],touch:[0;LIM],changes:[(0,0);LIM],depth:0,
            components:rev.len(),face_bound:rev.len()/2-n-1,
        };
        for (i,&t) in rev.iter().enumerate(){
            tab.vertices[i]=1<<((i/3).min(n-1)); // 4-valent site last
            tab.touch[i]=1<<t;
        }
        tab
    }
    fn join(&mut self, a:usize, b:usize)->bool {
        // a has no assigned successor and b no assigned predecessor.
        let x=self.first[a];
        if x==b {return true} // close an existing path
        let t=self.touch[b];
        if self.vertices[x]&self.vertices[b]!=0 || t&(1<<x)!=0 ||
            t&self.touch[x]!=0 || (self.touch[x]|t).count_ones() as usize>self.face_bound {return false}
        self.changes[self.depth]=(a,b); self.depth+=1;
        self.vertices[x]|=self.vertices[b];
        self.touch[x]|=t;
        self.last[x]=self.last[b];
        self.first[self.last[b]]=x;
        self.flip(t,x,b);
        self.components-=1;
        true
    }
    fn flip(&mut self, mut t:u128,x:usize,b:usize) {
        while t!=0 {
            let j=t.trailing_zeros() as usize; t&=t-1;
            self.touch[j]^=(1<<x)|(1<<b);
        }
    }
    fn undo(&mut self, depth:usize){
        while self.depth>depth {
            self.depth-=1;
            let (a,b)=self.changes[self.depth];
            let x=self.first[a];
            self.flip(self.touch[b],x,b);
            self.first[self.last[b]]=b;
            self.last[x]=a;
            self.touch[x]^=self.touch[b];
            self.vertices[x]^=self.vertices[b];
            self.components+=1;
        }
    }
}

#[derive(Default)]
struct Stats { tests:u64, contradictory:u64, free_space:u128, paths:u128, nodes:u64, hits:u64 }
struct Solver {
    n:usize,
    // Allowed rotations within a group are either all as indicated or all negated.
    groups:Vec<Vec<(usize,usize)>>,
    links:Links,
    twins:[usize;LIM],
}

fn detect_faces(row:&[Vec<usize>], v:usize, p:&mut Vec<usize>,
                rule:&mut [Vec<(usize,usize)>]) {
    // Enumerate simple cycles of length 3..5, once up to orientation.
    let z=row.len()-1;
    for &w in &row[v] {
        if w==p[0] && p.len()>=3 && p[1]<v {
            if p.contains(&z) {
                if p.len()>4 {continue}
                let i=p.iter().position(|&x|x==z).unwrap();
                let r=row[z].iter().position(|&x|x==p[i-1]).unwrap(); // z cannot be first
                if row[z][(r+2)%4]==p[(i+1)%p.len()] {continue}
            }
            let mut dir=0;
            for (i,&u) in p.iter().enumerate(){
                let a=p[(i+p.len()-1)%p.len()];
                let b=p[(i+1)%p.len()];
                let j=row[u].iter().position(|&x|x==a).unwrap();
                let d=usize::from(row[u][(j+1)%row[u].len()]!=b);
                if i==0 {dir=d;}
                else {
                    rule[u].push((p[0],dir^d));
                    rule[p[0]].push((u,dir^d));
                }
            }
        } else if w>p[0] && p.len()<5 && !p.contains(&w) {
            p.push(w);
            detect_faces(row,w,p,rule);
            p.pop();
        }
    }
}

impl Solver {
    fn init(row:&[Vec<usize>], force:bool)->Option<Solver>{
        let n=row.len();
        let mut twins=[0usize;LIM];
        let mut rule=vec![Vec::new();n];
        for (v,r) in row.iter().enumerate(){
            assert_eq!(r.len(),3+usize::from(v==n-1));
            for (j,&w) in r.iter().enumerate() {
                twins[3*v+j]=3*w+row[w].iter().position(|&x|x==v).unwrap();
            }
            if force {detect_faces(row,v,&mut vec![v],&mut rule);}
        }
        for i in 0..3*n+1 {assert_eq!(twins[twins[i]],i);}
        let links=Links::init(&twins[..3*n+1],n);
        let mut groups=Vec::new();
        let mut fixed=[FULL;K];
        let mut exposed=0u64;
        for _ in 0..n {
            let mut best=0;
            let mut root=FULL;
            for i in (0..n).rev() {
                if fixed[i]!=FULL {continue}
                let score= if i==n-1 {100000} else {
                    100*row[i].iter().filter(|&&x| (exposed>>x)&1!=0).count()+rule[i].len()
                };
                if root==FULL || score>best {best=score;root=i;}
            }
            if root==FULL {break}
            let mut group=vec![(root,0)];
            fixed[root]=0;
            let mut i=0;
            while i<group.len(){
                let (v,s)=group[i]; exposed|=1<<v;
                for &(w,delta) in &rule[v] {
                    if fixed[w]==FULL {
                        group.push((w,s^delta));
                        fixed[w]=s^delta;
                    } else if fixed[w]!=s^delta {return None}
                }
                i+=1;
            }
            groups.push(group);
        }
        Some(Self{n,groups,links,twins})
    }
    fn dfs(&mut self, i:usize, stats:&mut Stats){
        if i==self.groups.len() {
            stats.paths+=1;
            if self.links.components==self.links.face_bound+1 {stats.hits+=1;}
            return
        }
        let d=self.links.depth;
        let limit=if i==0 {1} else {2};
        for variant in 0..limit {
            stats.nodes+=1;
            let mut ok=true;
            'inside: for &(v,a) in &self.groups[i] {
                let len=3+usize::from(v==self.n-1);
                let step=if a==variant {1} else {len-1};
                for k in 0..len {
                    if !self.links.join(self.twins[3*v+k],3*v+(k+step)%len){
                        ok=false;break 'inside
                    }
                }
            }
            if ok {self.dfs(i+1,stats);}
            else {stats.paths+=1u128<<(self.groups.len()-i-1);}
            self.links.undo(d);
        }
    }
}

pub fn contraction(n:usize,q:&[(usize,usize)],x:usize,y:usize,force:bool)->(u64,u64) {
    let idx=|u:usize| if u==x||u==y {n-2} else {u-usize::from(u>x)-usize::from(u>y)};
    let mut r=vec![Vec::with_capacity(4);n-1];
    let mut arms=[Vec::with_capacity(2),Vec::with_capacity(2)];
    for &(a,b) in q {
        if (a,b)==(x,y) || (a,b)==(y,x) {continue}
        for (u,v) in [(a,b),(b,a)] {
            if u==x||u==y {arms[usize::from(u==y)].push(idx(v));}
            else { r[idx(u)].push(idx(v)); }
        }
    }
    for i in 0..2 {r[n-2].extend([arms[0][i],arms[1][i]]);}
    let mut ends=r[n-2].clone();ends.sort_unstable();ends.dedup();
    assert_eq!(ends.len(),4);
    if let Some(mut solver)=Solver::init(&r,force) {
        let mut stats=Stats::default();
        solver.dfs(0,&mut stats);
        assert_eq!(stats.paths,1u128<<(solver.groups.len()-1));
        (stats.nodes,stats.hits)
    } else {(0,0)}
}

fn verify(s:&str, stats:&mut Stats, force:bool) {
    let mut input=s.split_ascii_whitespace();
    let code=input.next().unwrap().as_bytes();
    let n=usize::from(code[0]-63);
    let mut q=Vec::new();
    for j in 1..n {for i in 0..j {
        let k=j*(j-1)/2+i;
        if ((code[1+k/6]-63)>>(5-k%6))&1!=0 {q.push((i,j));}
    }}
    assert_eq!(q.len(),3*n/2);
    let mask=input.next().map(|v|u64::from_str_radix(v,16).unwrap()).unwrap_or((1<<q.len())-1);
    assert_eq!(mask>>q.len(),0);
    for (m,&(x,y)) in q.iter().enumerate() {
        if (mask>>m)&1==0 {continue}
        let idx=|u:usize| if u==x||u==y {n-2} else {u-usize::from(u>x)-usize::from(u>y)};
        let mut r=vec![Vec::new();n-1];
        let mut arms=[Vec::new(),Vec::new()];
        for &(a,b) in &q {
            if (a,b)==(x,y) {continue}
            for (u,v) in [(a,b),(b,a)] {
                if u==x||u==y {arms[usize::from(u==y)].push(idx(v));}
                else { r[idx(u)].push(idx(v)); }
            }
        }
        for i in 0..2 {r[n-2].extend([arms[0][i],arms[1][i]]);}
        let mut ends=r[n-2].clone();ends.sort_unstable();ends.dedup();
        assert_eq!(ends.len(),4);
        stats.tests+=1;
        let prev=stats.hits;
        if let Some(mut solver)=Solver::init(&r,force){
            let weight=1u128<<(solver.groups.len()-1);
            stats.free_space+=weight;
            let old=stats.paths;
            solver.dfs(0,stats);
            assert_eq!(stats.paths-old,weight);
            if stats.hits!=prev {eprintln!("hit {s} {m} {}",stats.hits-prev);}
        } else {
            stats.contradictory+=1;
        }
    }
}
fn main() {
    let mut stats=Stats::default();
    let force=!std::env::args().any(|s|s=="--no-force");
    for line in io::stdin().lock().lines(){
        verify(&line.unwrap(),&mut stats,force);
    }
    assert_eq!(stats.paths,stats.free_space);
    println!("{} {} {} {} {}",stats.tests,stats.contradictory,stats.free_space,stats.nodes,stats.hits);
}

// The separate arm enumerator needs all satisfying signs and reuses this
// solver's partial path checks. Compiling the contraction program omits it.
#[cfg(arm_mode)]
pub mod arms {
    use super::*;

    pub fn enumerate(row:&[Vec<usize>], force:bool)->(u64,u128,Vec<u64>){
        let mut out=Vec::new();
        let Some(mut s)=Solver::init(row,force) else {return (0,0,out)};
        fn dfs(s:&mut Solver,i:usize,signs:u64,out:&mut Vec<u64>,st:&mut Stats) {
            if i==s.groups.len(){
                st.paths+=1;
                if s.links.components==s.links.face_bound+1 {out.push(signs);}
                return
            }
            let depth=s.links.depth;
            for variant in 0..if i==0 {1} else {2} {
                let mut key=signs;
                st.nodes+=1;
                let mut ok=true;
                'check:for &(v,b) in &s.groups[i] {
                    let degree=3+usize::from(v+1==s.n);
                    let neg=variant^b;
                    key|=(neg as u64)<<v;
                    for k in 0..degree {
                        if !s.links.join(s.twins[3*v+k],3*v+(k+if neg==1 {degree-1} else {1})%degree){
                            ok=false;break 'check
                        }
                    }
                }
                if ok {dfs(s,i+1,key,out,st);}
                else {st.paths+=1u128<<(s.groups.len()-i-1);}
                s.links.undo(depth);
            }
        }
        let mut st=Stats::default();
        dfs(&mut s,0,0,&mut out,&mut st);
        assert_eq!(st.paths,1u128<<(s.groups.len()-1));
        (st.nodes,st.paths,out)
    }
}
