// List possible relation spaces of k-term residuals in the repaired catalogue.
// Compile with rustc -O overlap.rs ; run overlap 5 > classes5.txt.
use std::{fs,env,collections::HashMap};
type Signature = [u64;3];
struct Census {
    k: usize,
    rows: [[usize;3];23],
    masks: [[u32;512];3],
    spans: [[usize;128];3],
    codes: [[u8;512];3], // nonzero = expression + 128, including zero
    counts: HashMap<Signature, u64>,
}
impl Census {
    fn visit(&mut self, n:usize, first:usize, ker:Signature, sz:[usize;3], in_span:[u32;3]) {
        if n+1==self.k {
            let mut possible = (!0u32<<first) & ((1u32<<23)-1);
            for h in 0..3 {if ker[h]==0 {possible &= in_span[h];}}
            while possible!=0 {
                let j=possible.trailing_zeros() as usize;
                possible&=possible-1;
                let mut key=ker;
                for h in 0..3 {
                    let x=self.codes[h][self.rows[j][h]];
                    if x!=0 {key[h]|=((x as u64&127)|(1<<n))<<(8*n);}
                }
                key.sort_unstable();
                *self.counts.entry(key).or_insert(0)+=1;
            }
            return
        }
        for j in first..=23-self.k+n {
            let mut k2=ker;
            let mut sz2=sz;
            let mut in2=in_span;
            for h in 0..3 {
                let v=self.rows[j][h];
                let id=self.codes[h][v];
                if id!=0 { k2[h]|=((id as u64&127)|(1<<n))<<(8*n); }
                else {
                    for i in 0..sz[h] {
                        let a=self.spans[h][i];
                        let b=a^v;
                        self.spans[h][i+sz[h]]=b;
                        self.codes[h][b]=self.codes[h][a]|(1<<n);
                        in2[h]|=self.masks[h][b];
                    }
                    sz2[h]*=2;
                }
            }
            self.visit(n+1,j+1,k2,sz2,in2);
            for h in 0..3 {for i in sz[h]..sz2[h]{ self.codes[h][self.spans[h][i]]=0; }}
        }
    }
}
fn main(){
    let k:usize=env::args().nth(1).unwrap().parse().unwrap();
    assert!((3..=7).contains(&k));
    let inp=fs::read("schemes.bin").unwrap();
    assert_eq!(inp.len(),64159*138);
    let mut s=Census{k,rows:[[0;3];23],masks:[[0;512];3],spans:[[0;128];3],codes:[[0;512];3],counts:HashMap::new()};
    for h in 0..3{s.codes[h][0]=128;}
    for block in inp.chunks_exact(138) {
        for j in 0..23 { for h in 0..3{
            let p=j*6+2*h;
            let v=u16::from_le_bytes([block[p],block[p+1]]) as usize;
            assert!(v>0 && v<512);
            s.rows[j][h]=v;
            s.masks[h][v]|=1<<j;
        }}
        s.visit(0,0,[0;3],[1;3],[0;3]);
        for r in s.rows {for h in 0..3{s.masks[h][r[h]]=0;}}
    }
    let mut pairs:Vec<_>=s.counts.into_iter().collect();
    pairs.sort_unstable();
    for ([a,b,c],n) in pairs {println!("{} {} {} {}",a,b,c,n);}
}
