//! Find an explicit Tait coloring, encoded by its first perfect matching.
//! The input row is the flattened cubic adjacency table, with no size.
//! A failed bounded attempt is never interpreted as non-colorability.
use std::io::{self,BufRead,Write};

struct Search{
    adj:Vec<[usize;3]>,
    reverse:Vec<[usize;3]>,
    used:Vec<u8>,
    paint:Vec<[u8;3]>,
    quota:i64,
    seed:usize
}
impl Search{
    fn new(v:Vec<usize>)->Self{
        assert_eq!(v.len()%3,0);
        let adj:Vec<[usize;3]>=v.chunks(3).map(|a|a.try_into().unwrap()).collect();
        let n=adj.len();
        let reverse=(0..n).map(|i|adj[i].map(|j|adj[j].iter().position(|&k|k==i).unwrap())).collect();
        Self{adj,reverse,used:vec![0;n],paint:vec![[0;3];n],quota:0,seed:0}
    }
    fn find(&mut self,left:usize)->bool{
        if left==0{return true}
        self.quota-=1;
        if self.quota<0{return false}
        let n=self.adj.len();
        let mut best=4;
        let mut data=(n,0,n,0);
        let start=if self.seed==0 {0} else {(self.seed*5347+left*173)%n};
        for i in (start..n).chain(0..start){
            if self.used[i]==7 {continue}
            for j in 0..3{
                let k=self.adj[i][j];
                if self.paint[i][j]!=0 || k<i {continue}
                let p=7 ^ (self.used[i] | self.used[k]);
                if p==0 {return false}
                if p.count_ones()<best{
                    data=(i,j,k,p);
                    best=p.count_ones();
                }
            }
        }
        let (i,j,k,mut p)=data;
        let r=self.reverse[i][j];
        if left==3*n/2{p&=1;}
        for z in 0..3{
            let c=1<<((z+self.seed+left)%3);
            if c&p==0{continue}
            self.used[i]|=c;self.used[k]|=c;
            self.paint[i][j]=c;self.paint[k][r]=c;
            if self.find(left-1){return true}
            self.used[i]^=c;self.used[k]^=c;
            self.paint[i][j]=0;self.paint[k][r]=0;
            if self.quota<0 {break}
        }
        false
    }
}
fn main(){
    let mut out=io::BufWriter::new(io::stdout());
    for (n,line) in io::stdin().lock().lines().enumerate(){
        let mut s=Search::new(line.unwrap().split_ascii_whitespace().map(|x|x.parse().unwrap()).collect());
        for seed in 0..128{
            s.seed=seed;
            s.quota=2000+(seed/12) as i64*10000;
            if s.find(s.adj.len()*3/2) {break}
            assert!(s.quota<0 && seed<127, "unresolved graph {}",n+1);
        }
        write!(out,"!").unwrap();
        for r in s.paint{
            write!(out,"{}",r.iter().position(|&c|c==1).unwrap()).unwrap();
        }
        writeln!(out).unwrap();
    }
}
