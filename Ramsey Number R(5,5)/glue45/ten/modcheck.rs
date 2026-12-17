// Check the labelled 22 by 22 Gram obstruction without fraction-free arithmetic.
// Every side matrix is determined directly by the displayed vertex adjacencies.
use std::collections::BTreeSet;
use std::{fs,env};
const N:usize=22;
type Matrix=[[i64;N];N];
type Item=[u32;24];
fn prime(n:i64)->bool{n>1&&(2..=n.isqrt()).all(|i|n%i!=0)}
fn power(mut a:i64,mut e:i64,p:i64)->i64{
    let mut r=1;
    while e>0 {if e&1!=0{r=r*a%p} a=a*a%p;e/=2}
    r
}
fn det(mut m:Matrix,p:i64)->i64{
    let mut ans=1;
    for i in 0..N{
        let Some(j)=(i..N).find(|&j|m[j][i]%p!=0) else{return 0};
        if j!=i{ans=p-ans;m.swap(i,j)}
        let a=m[i][i]%p;
        ans=ans*a%p;
        let inv=power(a,p-2,p);
        assert_eq!(a*inv%p,1);
        for r in i+1..N{
            let k=m[r][i]*inv%p;
            for s in i..N{
                m[r][s]=(m[r][s]-k*m[i][s]).rem_euclid(p);
            }
            assert_eq!(m[r][i],0)
        }
    }
    ans
}
fn gram(a:&Item)->Matrix{
    let edge=|i:usize,j:usize|i64::from((a[i+2]>>j)&1);
    let mut m=[[0;N];N];
    for i in 0..N{
        assert!(a[i+2]<1<<22&&a[i+2].count_ones()==10);
        assert_eq!(edge(i,i),0);
        for j in 0..N{
            assert_eq!(edge(i,j),edge(j,i));
            let both:i64=(0..N).map(|k|edge(i,k)*edge(k,j)).sum();
            m[i][j]=10+11*i64::from(i==j)-edge(i,j)-both;
            assert!((0..=11).contains(&m[i][j]));
        }
        assert_eq!(m[i][i],11);
        assert!(m[i].iter().map(|v|v*v).sum::<i64>()<37*37);
    }
    m
}
fn parse<'a>(s:impl Iterator<Item=&'a str>)->Item{
    s.map(|t|t.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap()
}
fn main(){
    let primes=[998244353,469762049,167772161,754974721,1000000007];
    for (i,&p) in primes.iter().enumerate(){
        assert!(p>100_000_000 && p<1_100_000_000 && prime(p) && !primes[..i].contains(&p))
    }
    // Each row norm <37. Agreement modulo the five primes specifies an integer
    // in [-37^22,37^22] uniquely, since their product exceeds 10^40.
    let bound=37i128.pow(22);assert!(2*bound<10i128.pow(38));
    let mut states=BTreeSet::new();
    for code in env::args().skip(1){
        assert!(states.insert(code.clone()));
        let mut pending=BTreeSet::new();
        for line in fs::read_to_string(format!("state{code}.txt")).unwrap().lines(){
            let mut a=line.split_whitespace();
            assert_eq!(a.next(),Some("22"));assert_eq!(a.next(),Some("10"));
            assert!(pending.insert(parse(a)),"duplicate conclusion")
        }
        let n=pending.len();
        let mut largest=0;
        for line in fs::read_to_string(format!("state{code}.mod")).unwrap().lines(){
            let mut w=line.split_whitespace();
            let d=w.next().unwrap().parse::<i128>().unwrap();
            let p=w.next().unwrap().parse::<i64>().unwrap();
            let v=w.next().unwrap().parse::<i64>().unwrap();
            let item=parse(w);
            assert!(pending.remove(&item),"unexpected row");
            let m=gram(&item);
            assert!((-bound..=bound).contains(&d));
            for &q in &primes{
                assert_eq!(det(m,q) as i128,d.rem_euclid(q.into()),"determinant mismatch")
            }
            assert!((3..=4096).contains(&p)&&prime(p),"invalid modulus");
            assert_eq!(det(m,p),v,"wrong residue");
            assert!((0..p).all(|j|j*j%p!=v),"square residue");
            largest=largest.max(p);
        }
        assert!(pending.is_empty(),"missing arithmetic obstruction");
        println!("VERIFIED {} modular exclusions for state {}, largest modulus {}",n,code,largest);
    }
    assert!(!states.is_empty());
}
