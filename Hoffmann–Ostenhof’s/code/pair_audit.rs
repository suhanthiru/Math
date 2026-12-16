//! Independent scoring using all proper words starting with the colors 0,1.
//! Invoke through pair_audit.py or pass n and the uncompressed weights on stdin.
use std::{collections::HashMap,env,io::{self,BufRead}};

struct Test {
    n: usize,
    table: HashMap<(u32,usize),i64>,
    total:u64, kept:u64, low:i64,
    w: Vec<usize>,
}
impl Test {
    fn visit(&mut self,i:usize) {
        if i==self.n {
            if self.w[i-1]!=0 { self.check(); }
            return;
        }
        for a in 0..3 {
            if a!=self.w[i-1] { self.w[i]=a; self.visit(i+1); }
        }
    }
    fn check(&mut self) {
        self.total+=6;
        let w=&self.w;
        let n=self.n;
        let mut count=[0;3];
        for &x in w { count[x]+=1; }
        if count.contains(&1)||count.contains(&2) {return;}
        self.kept+=6;
        let mut f=[0u32;32];
        let mut b=[0u32;32];
        let mut e=[0i64;32];
        for i in 0..n {
            e[i]=if w[(i+n-1)%n]==w[(i+1)%n] {1} else {-1};
            for j in 0..n {
                if w[i]==w[j] {
                    f[i]|=1<<((j+n-i)%n);
                    b[i]|=1<<((i+n-j)%n);
                }
            }
        }
        let mut doubled=0i64;
        for i in 0..n {
            doubled+=2*e[i]*self.table.get(&(f[i].min(b[i]),0)).unwrap_or(&0);
            if count[w[i]]<4 {continue;}
            // Each unordered pair contributes twice, once at each starting point.
            for j in 0..n {
                if i==j||w[i]!=w[j] {continue;}
                let d=(i.abs_diff(j)).min(n-i.abs_diff(j));
                let mut code=u32::MAX;
                for (r,s) in [(i,j),(j,i)] {
                    if (r+d)%n==s { code=code.min(f[r]); }
                    if (s+d)%n==r { code=code.min(b[r]); }
                }
                assert_ne!(code,u32::MAX);
                doubled+=e[i]*e[j]*self.table.get(&(code,d)).unwrap_or(&0);
            }
        }
        assert!(doubled>=2 && doubled%2==0,"word {:?}, doubled score {}",w,doubled);
        self.low=self.low.min(doubled/2);
    }
}
fn main(){
    let n:usize=env::args().nth(1).unwrap().parse().unwrap();
    assert!((4..=31).contains(&n));
    let mut t=Test{n,table:HashMap::new(),total:0,kept:0,low:i64::MAX,w:vec![0;n]};
    t.w[1]=1;
    for line in io::stdin().lock().lines(){
        let row:Vec<i64>=line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        assert!(row.len()==3 && row[0]>0 && row[0]<(1<<n) && row[1]>=0 && row[1]<=n as i64/2);
        assert!(row[2]!=0 && row[2].unsigned_abs()<(1<<44));
        assert!(t.table.insert((row[0] as u32,row[1] as usize),row[2]).is_none());
    }
    t.visit(2);
    assert_eq!(t.total as i64,(1i64<<n)+if n%2==0 {2} else {-2});
    assert!(t.kept>0);
    println!("{} {} {} {} {}",n,t.total,t.kept,t.table.len(),t.low);
}
