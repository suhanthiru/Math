//! Insert one edge in uncolorable cubic graphs. Look for adjacent
//! black edges both parallel to it in (possibly different) Tait colorings.
//! Input: one simple cubic graph per line (short graph6), order <= 30.
use std::io::{self,BufRead};
const N:usize=32;
const M:usize=48;
type Edge=(usize,usize);
struct Graph {
    n:usize,m:usize,inc:[u64;N],ends:[Edge;M],other:[u32;M],
}
fn set(mut x:u64)->impl Iterator<Item=usize>{
    std::iter::from_fn(move || if x==0 {None} else {
        let v=x.trailing_zeros() as usize;
        x&=x-1; Some(v)
    })
}
impl Graph {
    fn new(n:usize)->Self{
        Self{n,m:0,inc:[0;N],ends:[(0,0);M],other:[0;M]}
    }
    fn add(&mut self,e:Edge){
        let (u,v)=e;
        assert!(u!=v&&u<self.n&&v<self.n);
        self.inc[u]|=1<<self.m;
        self.inc[v]|=1<<self.m;
        self.ends[self.m]=e;
        self.other[self.m]=(1<<u)|(1<<v);
        self.m+=1;
    }
    fn read(s:&str)->Self{
        let n=(s.as_bytes()[0]-63)as usize;
        assert!(n<=N-2);
        let mut g=Self::new(n);
        let mut bits=s.bytes().skip(1).flat_map(|k|(0..6).rev().map(move|i|(k-63)>>i&1));
        for v in 0..n{for u in 0..v{
            if bits.next().unwrap()>0{g.add((u,v));}
        }}
        assert!(g.inc[..n].iter().all(|x|x.count_ones()==3));
        g
    }
    fn expand(&self,p:usize,q:usize)->Self{
        let mut g=Self::new(self.n+2);
        for i in 0..self.m{
            let (u,v)=self.ends[i];
            g.add((u,if i==p{self.n}else if i==q{self.n+1}else{v}));
        }
        g.add((self.n,self.ends[p].1));
        g.add((self.n+1,self.ends[q].1));
        g.add((self.n,self.n+1));
        g
    }
    fn solve(&self,hole:usize)->bool{
        let all=(1u64<<self.m)-1;
        let (left,two)=if hole<self.m {(all^(1<<hole),self.other[hole])}else{(all,0)};
        self.search(left,0,two,&mut [0;N],0)
    }
    fn search(&self,left:u64,one:u32,two:u32,a:&mut [u8;N],high:u8)->bool{
        if left==0{return true}
        let rem=if one!=0{one}else{two};
        let b=if rem==0{left}else{left&self.inc[rem.trailing_zeros()as usize]};
        let i=b.trailing_zeros()as usize;
        let (u,v)=self.ends[i];let e=self.other[i];
        let lo=if one!=0{a[one.trailing_zeros()as usize]}else{1};
        let hi=if one!=0{lo}else{3.min(high+1)};
        for x in lo..=hi {
            if x==0 || one>>u&1>0 && x!=a[u] || one>>v&1>0 && x!=a[v] ||
                two>>u&1>0 && x==a[u] || two>>v&1>0 && x==a[v] {continue}
            a[u]^=x;a[v]^=x;
            if self.search(left^(1<<i),(one&!e)|(two&e),(two&!e)|(e&!(one|two)),a,high.max(x)){
                return true;
            }
            a[u]^=x;a[v]^=x;
        }
        false
    }
    // Complementary 2-factors of perfect matchings. A candidate
    // insertion requires p and q on the only two odd circuits.
    fn matching(&self,free:u32,used:u64,pairs:&mut [[u64;M];M],s:&mut [u64;8]){
        if free!=0 {
            let u=free.trailing_zeros()as usize;
            for t in set(self.inc[u]){
                if self.other[t]&free==self.other[t]{
                    self.matching(free^self.other[t],used|(1<<t),pairs,s)
                }
            }
            return;
        }
        s[2]+=1;
        let mut odd=[0u64;2];let mut j=0;
        let mut side=0u32;let mut todo=(1u32<<self.n)-1;
        while todo!=0{
            let mut v=todo.trailing_zeros()as usize;
            let mut seen=0u32;let mut edges=0u64;
            while seen>>v&1==0 {
                seen|=1<<v;
                let t=(self.inc[v]&!(edges|used)).trailing_zeros()as usize;
                edges|=1<<t;
                v=(self.other[t]^(1<<v)).trailing_zeros()as usize;
            }
            if seen.count_ones()%2!=0{
                if j>=2{return}
                if j==0{side=seen;}
                odd[j]=edges;j+=1;
            }
            todo^=seen;
        }
        assert!(j!=0,"colorable input");
        let mut join=0;
        let mut side2=0u32;
        for t in set(odd[1]){side2|=self.other[t];}
        for t in set(used){if self.other[t]&side!=0 && self.other[t]&side2!=0{join|=1<<t;}}
        if join==0{return}
        s[3]+=1;
        for p in set(odd[0]){for q in set(odd[1]){
            pairs[p.min(q)][p.max(q)]|=join;
        }}
    }
    fn search_expansions(&self,s:&mut [u64;8])->Option<(usize,usize,usize,usize)>{
        s[0]+=1;s[1]+=((self.m-1)*self.m/2)as u64;
        let mut a=[[0u64;M];M];
        self.matching((1u32<<self.n)-1,0,&mut a,s);
        for p in 0..self.m {for q in p+1..self.m {
            let rel=a[p][q];
            if rel==0{continue}
            s[4]+=1;
            // The expansion of two adjacent edges has a triangle and
            // cannot have a black inserted edge. Such rel is empty.
            assert_eq!(self.other[p]&self.other[q],0);
            let mut test=0;
            for x in &self.inc[..self.n]{
                if (x&rel).count_ones()>=2{test|=x&rel;}
            }
            if test==0{continue}
            s[5]+=1;
            let g=self.expand(p,q);
            let mut saved=[M;N];
            for i in set(test){
                s[6]+=1;
                if g.solve(i){continue}
                s[7]+=1;
                let (u,v)=g.ends[i];
                for k in [u,v]{
                    if saved[k]!=M{return Some((p,q,i,saved[k]))}
                    saved[k]=i;
                }
            }
        }}
        None
    }
}
fn main(){
    let mut prev=0;
    let mut tot=[0u64;8];
    println!("input_order,inputs,insertions,matchings,factors_with_odd_join,possible_insertions,adjacent_candidates,deletion_checks,black");
    for line in io::stdin().lock().lines(){
        let ss=line.unwrap();
        let g=Graph::read(&ss);
        if prev!=0&&prev!=g.n{
            print!("{prev}");for a in tot{print!(",{a}");}println!();tot=[0;8];
        }
        prev=g.n;
        if let Some(r)=g.search_expansions(&mut tot){
            let bigger=g.expand(r.0,r.1);
            assert!(bigger.solve(M)&&!bigger.solve(bigger.m-1));
            println!("HIT {} {:?} {:?} {:?}",ss,r,tot,&bigger.ends[..bigger.m]);
            return
        }
        if tot[0]%5000==0{eprintln!("order {prev} {tot:?}");}
    }
    print!("{prev}");for a in tot{print!(",{a}");}println!();
}
