// Integer check on the small signed graph of vertices with nonzero discrepancy.
// First specify all chains through the degree-two vertices. Then fill in every
// feasible signed edge between the remaining vertices. No external input.
use std::collections::BTreeSet;
type Matrix=Vec<Vec<i64>>;
const PRIMES:[i64;6]=[998244353,469762049,167772161,754974721,1000000007,1004535809];
fn power(mut a:i64,mut e:i64,p:i64)->i64{
    let mut r=1;
    while e>0{if e&1!=0{r=r*a%p}a=a*a%p;e/=2}
    r
}
fn rank_mod(a:&Matrix,shift:i64,p:i64)->usize{
    let mut m=a.clone();let n=m.len();
    for i in 0..n{m[i][i]+=shift}
    let mut r=0;
    for j in 0..n{
        let Some(i)=(r..n).find(|&i|m[i][j].rem_euclid(p)!=0) else{continue};
        m.swap(i,r);
        let v=power(m[r][j].rem_euclid(p),p-2,p);
        assert_eq!((v*m[r][j]).rem_euclid(p),1);
        for k in r+1..n{
            if m[k][j]==0{continue}
            let c=(m[k][j]*v).rem_euclid(p);
            for t in j..n{m[k][t]=(m[k][t]-c*m[r][t]).rem_euclid(p)}
            assert_eq!(m[k][j],0)
        }
        r+=1
    }
    r
}
fn rank(g:&Matrix,shift:i64)->usize{
    // Every minor is bounded by 22^32 < 10^48. The product of the
    // six distinct primes exceeds 10^48. Take the maximum residue rank.
    assert!(g.len()<=32 && shift.abs()<=2);
    for row in g{assert!(row.iter().map(|x|x.abs()).sum::<i64>()<=20)}
    PRIMES.iter().map(|&p|rank_mod(g,shift,p)).max().unwrap()
}
fn determinant(a:&Matrix,p:i64)->i64{
    let mut m=a.clone();let n=m.len();let mut d=1i64;
    for i in 0..n{
        for v in &mut m[i]{*v*=4}
        m[i][i]+=45;
    }
    for j in 0..n{
        let Some(i)=(j..n).find(|&i|m[i][j].rem_euclid(p)!=0) else{return 0};
        if i!=j{d=p-d;m.swap(j,i)}
        let u=m[j][j].rem_euclid(p);d=d*u%p;
        let inv=power(u,p-2,p);
        assert_eq!(u*inv%p,1);
        for k in j+1..n{
            let q=(inv*m[k][j]).rem_euclid(p);
            for i in j..n{m[k][i]=(m[k][i]-q*m[j][i]).rem_euclid(p)}
        }
    }
    d
}
fn reject(g:&Matrix,c:usize,s:usize)->usize{
    let n=g.len();assert_eq!(s,n+4*c);
    let r0=2*c+rank_mod(g,0,PRIMES[0]);
    let r1=r0+r0%2;
    if 44*r1>s*(s-2)+s%2{return 0}
    let r=rank(g,0)+2*c;
    if r%2!=0||44*r>s*(s-2)+s%2{return 0}
    let p=n-rank(g,-2)+c;
    let q=n-rank(g,2)+c;
    if p%2!=0||q%2!=0{return 1}
    let other=r-p-q;
    if (45*other+8*q)>(n*n-n)+8*p{return 2}
    // The determinant on the image times a square power of 45.
    for prime in (3i64..4096).step_by(2){
        if (2..=prime.isqrt()).any(|k|prime%k==0){continue}
        let v=determinant(g,prime)*power(37*53,c as i64,prime)%prime*power(45,(n%2) as i64,prime)%prime;
        if (0..prime).all(|x|x*x%prime!=v){return 3}
    }
    panic!("UNCERTIFIED s={s}, c={c}, r={r}, p={p}, q={q}, {g:?}")
}

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum Type{
    Single(i64),Ring(i64),Bridge(i64,i64,i64),Twins(i64,i64,i64,i64),
}
use Type::*;
impl Type{
    fn cost(self)->usize{
        match self{
            Single(a)|Ring(a)=>(a-1) as usize,
            Bridge(a,b,_)|Twins(a,b,_,_)=>(a+b-2) as usize,
        }
    }
    fn fresh(self)->usize{match self{
        Single(_)=>0,Ring(_)=>3,Bridge(..)=>2,Twins(_,_,u,v)=>(u+v) as usize
    }}
    fn heavy(self)->usize{match self{Single(_)|Ring(_)=>1,_=>2}}
}
fn list(b:usize)->Vec<Type>{
    let mut out=BTreeSet::new();
    for x in 2..=b as i64+1{
        out.insert(Single(x));out.insert(Ring(x));
        for y in x..=b as i64+2-x{
            for sign in [-1,1]{out.insert(Bridge(x,y,sign));}
            for pos in 0..=x{for neg in 0..=x{
                if pos+neg==0||x==y&&pos>neg{continue}
                out.insert(Twins(x,y,pos,neg));
            }}
        }
    }
    out.into_iter().collect()
}
fn edge(g:&mut Matrix,i:usize,j:usize,w:i64){g[i][j]=w;g[j][i]=w}
struct Stats{n:u64,answers:[u64;4]}
struct Work{
    s:usize,c:usize,twins:Vec<bool>,weights:Vec<i64>,matrix:Matrix,remaining:Vec<[i64;2]>,lo:Matrix,
}
impl Work{
    fn build(steps:&[Type],s:usize,c:usize)->Self{
        let h:usize=steps.iter().map(|t|t.heavy()).sum();
        let n=s-4*c;let mut g=vec![vec![0;n];n];
        let mut lo=vec![vec![-7;h];h];
        let mut weights=vec![];let mut j=h;
        for &t in steps{
            let i=weights.len();
            match t{
                Single(x)=>weights.push(x),
                Ring(x)=>{
                    weights.push(x);
                    edge(&mut g,i,j,1);edge(&mut g,j,j+1,-1);
                    edge(&mut g,j+1,j+2,1);edge(&mut g,j+2,i,-1);j+=3;
                }
                Bridge(x,y,sign)=>{
                    weights.extend([x,y]);
                    edge(&mut g,i,j,sign);edge(&mut g,j,j+1,-sign);edge(&mut g,j+1,i+1,sign);
                    j+=2;
                }
                Twins(x,y,pos,neg)=>{
                    weights.extend([x,y]);
                    for k in 0..pos+neg{
                        let v=if k<pos{1}else{-1};
                        edge(&mut g,i,j,v);edge(&mut g,i+1,j,-v);j+=1;
                    }
                    // These pos+neg light vertices and all outside vertices
                    // see both ends of the pair in the same colour.
                    lo[i][i+1]=(pos+neg+25-s as i64).div_euclid(2);
                }
            }
        }
        assert_eq!(h,weights.len());assert_eq!(n,j);
        let mut need=vec![[0;2];h];
        for i in 0..h{
            need[i]=[weights[i];2];
            for &x in &g[i]{if x!=0{need[i][usize::from(x>0)]-=x.abs()}}
            assert!(need[i].iter().all(|&x|x>=0));
        }
        let mut twins=vec![false;h];let mut pos=0;
        for i in 0..steps.len(){
            if i>0 && steps[i].heavy()==1 && steps[i]==steps[i-1]{twins[pos]=true}
            pos+=steps[i].heavy()
        }
        Self{s,c,twins,weights,matrix:g,remaining:need,lo}
    }
    fn fill(&mut self,i:usize,j:usize,stat:&mut Stats){
        let h=self.weights.len();
        if i==h{
            for (i,row) in self.matrix.iter().enumerate(){
                assert_eq!(row.iter().sum::<i64>(),0);
                assert_eq!(row.iter().map(|x|x.abs()).sum::<i64>(),2*self.weights.get(i).copied().unwrap_or(1));
            }
            stat.answers[reject(&self.matrix,self.c,self.s)]+=1;
            return
        }
        if j>=h{
            if self.remaining[i]==[0,0]{self.fill(i+1,i+2,stat)}
            return
        }
        for k in 0..=1{
            if self.remaining[i][k]>self.remaining[j..].iter().map(|v|v[k]).sum(){return}
        }
        let a=self.remaining[i];let b=self.remaining[j];
        let mut low=self.lo[i][j].max(-a[0].min(b[0]));
        if j>i+1 && self.twins[j] && (0..i).all(|k|self.matrix[k][j]==self.matrix[k][j-1]){
            low=low.max(self.matrix[i][j-1])
        }
        let high=3.min(a[1].min(b[1]));
        for v in low..=high{
            let k=usize::from(v>0);
            self.remaining[i][k]-=v.abs();self.remaining[j][k]-=v.abs();
            edge(&mut self.matrix,i,j,v);
            self.fill(i,j+1,stat);
            self.remaining[i][k]+=v.abs();self.remaining[j][k]+=v.abs()
        }
    }
}
fn select(types:&[Type],b:usize,s:usize,left:usize,steps:&mut Vec<Type>,stats:&mut Stats){
    if b==0{
        if left%4==0{
            let mut w=Work::build(steps,s,left/4);
            if s==25 && w.weights.len()==9 && steps.iter().any(|&t|match t {
                Single(_)=>false,Twins(_,_,x,y)=>x+y!=1,_=>true
            }) {return}
            stats.n+=1;
            let p=w.remaining.iter().map(|v|v[0]).sum::<i64>();
            let q=w.remaining.iter().map(|v|v[1]).sum::<i64>();
            if p%2==0&&q%2==0{w.fill(0,1,stats)}
        }
        return
    }
    for (i,&t) in types.iter().enumerate(){
        let cost=t.cost();let size=t.fresh()+t.heavy();
        if cost>b||size>left{continue}
        steps.push(t);
        select(&types[i..],b-cost,s,left-size,steps,stats);
        steps.pop();
    }
}
fn main(){
    for (i,&p) in PRIMES.iter().enumerate(){
        assert!(p>100000000&&p<1100000000&&!PRIMES[..i].contains(&p));
        assert!((2..=p.isqrt()).all(|i|p%i!=0))
    }
    assert!(22u64.pow(4)<1000000);
    let mut total=0u64;
    for w in 13usize..=17{
        for s in (25..=(2*w-1).min(32)).rev(){
            let b=2*w-s;
            assert!(b<=9&&35-s>(3+b)/2);
            let mut stats=Stats{n:0,answers:[0;4]};
            select(&list(b),b,s,s,&mut vec![],&mut stats);
            let n=stats.answers.iter().sum::<u64>();total+=n;
            println!("W {} s {} path lists {} completions {} rejections {:?}",w,s,stats.n,n,stats.answers)
        }
    }
    assert!(total>0);
    println!("VERIFIED {} signed path completions",total)
}
