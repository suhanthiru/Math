//! Heuristic binary W search. No negative conclusions from these walks.
//! Mode 0 walks full rank-23 schemes, modes 1 and 2 keep W fixed and
//! walk ordinary decompositions of T+W. All moves are exact over F2.
mod space;
use space::{tr,rank};
type T=[u16;3];
type W=[T;3];
type M=[u128;9];
fn value(s:&[T])->M{
    let mut v=[0;9];
    for &[a,b,c]in s{
        assert!(a>0&&b>0&&c>0&&a<512&&b<512&&c<512);
        let mut m=0;
        for i in 0..9{if b>>i&1!=0{m^=(c as u128)<<(9*i)}}
        for j in 0..9{if a>>j&1!=0{v[j]^=m}}
    }v
}
fn target()->M{
    let mut y=[0;9];for i in 0..3{for j in 0..3{for k in 0..3{y[3*i+j]^=1u128<<(9*(3*j+k)+3*k+i)}}}y
}
fn check(s:&[T],w:Option<W>){
    let mut v=value(s);if let Some(t)=w{for (x,y)in v.iter_mut().zip(value(&t)){*x^=y}}
    assert_eq!(v,target());
}
fn get(buf:&[u8],k:usize)->Vec<T>{
    let mut s=vec![];
    for a in buf[138*k..138*(k+1)].chunks_exact(6){
        s.push([u16::from_le_bytes([a[0],a[1]]),u16::from_le_bytes([a[2],a[3]]),tr(u16::from_le_bytes([a[4],a[5]])as usize)as u16])
    }
    check(&s,None);s
}
struct R(u64);
impl R{
    fn num(&mut self,n:usize)->usize{
        self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;
        ((self.0 as u128*n as u128)>>64)as usize
    }
}
fn build(h:usize,x:u16,b:u16,c:u16)->T{
    let mut a=[0;3];a[h]=x;a[(h+1)%3]=b;a[(h+2)%3]=c;a
}
// Rewrite a repeated pair as a*y*c + a*b*z. Three possible directions
// b*c give the tangent condition. The unchanged third A is the transverse.
fn pivots(s:&[T],h:usize,i:usize,j:usize)->[(T,T);3]{
    let (k,l)=((h+1)%3,(h+2)%3);
    let (a,y,c,b,z)=(s[i][h],s[i][k],s[i][l],s[j][k],s[j][l]);
    assert_eq!(a,s[j][h]);
    [(s[i],s[j]),(s[j],s[i]),(build(h,a,y,c^z),build(h,a,y^b,z))]
}
fn from_wedge(s:&[T],r:&mut R)->Option<(W,Vec<T>)>{
    let mut count=0;let mut best=None;
    for h in 0..3{
        let (k,l)=((h+1)%3,(h+2)%3);
        for j in 1..s.len(){for i in 0..j{
            if s[i][h]!=s[j][h]{continue}
            for (u,v)in pivots(s,h,i,j){
                for (p,&w)in s.iter().enumerate(){
                    if p==i||p==j{continue}
                    let mut rem=w;let special=build(h,w[h],v[k],u[l]);
                    if w[k]==v[k]{rem[l]^=u[l]}
                    else if w[l]==u[l]{rem[k]^=v[k]}
                    else{continue}
                    count+=1;
                    if r.num(count)>0{continue}
                    let mut a=s.to_vec();a[p]=rem;a.swap_remove(j);a.swap_remove(i);
                    if rem.contains(&0){a.retain(|t|!t.contains(&0))}
                    let w=[special,u,v];check(&a,Some(w));
                    best=Some((w,a));
                }
            }
        }}
    }
    best
}
fn save(s:&[T],w:W,name:&str){
    assert_eq!(s.len(),20);check(s,Some(w));
    let mut out=String::new();
    for &[x,y,z] in w.iter().chain(s){out.push_str(&format!("{} {} {}\n",x,y,z))}
    std::fs::write(format!("{}.witness",name),out).unwrap();
    println!("binary W solution {}",name)
}
#[derive(Default,Debug)]
struct Report{
    restarts:u64,miss:u64,steps:u64,flips:u64,expansions:u64,merges:u64,
    tests:u64,distinct:u64,far:u64,best:usize,types:[u64;4],digest:u64,
}
fn hash(s:&[T])->u64{
    let mut y=0;
    for &[a,b,c]in s{
        let mut v=((a as u64)<<18)|((b as u64)<<9)|c as u64;
        v=v.wrapping_mul(0x9e3779b97f4a7c15);
        v=(v^(v>>30)).wrapping_mul(0xbf58476d1ce4e5b9);
        v=(v^(v>>27)).wrapping_mul(0x94d049bb133111eb);
        y^=v^(v>>31)
    }y
}
struct State{
    occ:[[u32;512];3],moves:Vec<(usize,usize,usize)>,recent:[u64;128],
}
impl State{
    fn fill(&mut self,s:&[T]){
        self.moves.clear();
        for (j,t)in s.iter().enumerate(){
            for h in 0..3{
                let m=&mut self.occ[h][t[h]as usize];let mut old=*m;
                while old!=0{
                    let i=old.trailing_zeros()as usize;old&=old-1;
                    self.moves.push((h,i,j))
                }
                *m|=1<<j
            }
        }
    }
    fn clear(&mut self,s:&[T]){
        for t in s{for h in 0..3{self.occ[h][t[h]as usize]=0}}
    }
    fn triangle(&self,s:&[T])->Option<(usize,usize,usize,W)>{
        for &(h,i,j)in &self.moves{
            let (k,l)=((h+1)%3,(h+2)%3);
            for (u,v) in pivots(s,h,i,j){
                let matches=self.occ[k][v[k]as usize]&self.occ[l][u[l]as usize];
                if matches!=0{
                    let p=matches.trailing_zeros()as usize;
                    assert!(p!=i&&p!=j&&s[p][h]!=u[h]);
                    return Some((i,j,p,[s[p],u,v]))
                }
            }
        }None
    }
    fn merge(&self,s:&mut Vec<T>)->bool{
        for &(h,i,j)in &self.moves{
            let (k,l)=((h+1)%3,(h+2)%3);
            if s[i][k]==s[j][k]||s[i][l]==s[j][l]{
                let p=if s[i][k]==s[j][k]{l}else{k};
                let v=s[j][p];s[i][p]^=v;s.swap_remove(j);
                if s[i][p]==0{s.swap_remove(i);}
                return true
            }
            // Three terms with the same h and collinear k or l reduce to two.
            let other=self.occ[h][s[i][h]as usize]&!(1<<i|1<<j);
            if other!=0{
                for (u,v)in [(k,l),(l,k)]{
                    let x=self.occ[u][(s[i][u]^s[j][u])as usize]&other;
                    if x!=0{
                        let p=x.trailing_zeros()as usize;let y=s[p][v];s[i][v]^=y;s[j][v]^=y;
                        s.swap_remove(p);s.retain(|t|!t.contains(&0));return true
                    }
                }
            }
        }false
    }
}
fn flip(s:&mut[T],h:usize,i:usize,j:usize){
    let(k,l)=((h+1)%3,(h+2)%3);
    let a=s[j][k];let b=s[i][l];s[i][k]^=a;s[j][l]^=b;
}
fn plus(s:&mut Vec<T>,r:&mut R){
    let n=s.len();
    let i=r.num(n);let mut j=r.num(n-1);if j>=i{j+=1}
    let h=r.num(3);let (k,l)=if r.num(2)==0{((h+1)%3,(h+2)%3)}else{((h+2)%3,(h+1)%3)};
    let x=s[i];let y=s[j];let mut t=x;
    s[i][k]^=y[k];s[j][h]^=x[h];
    t[k]=y[k];t[l]^=y[l];s.push(t);s.retain(|v|!v.contains(&0));
}

fn run(args:&[String]){
    let src=std::fs::read("schemes.bin").unwrap();assert_eq!(src.len(),64159*138);
    let a:Vec<usize>=args[..5].iter().map(|x|x.parse().unwrap()).collect();
    let (m,count,steps,budget)=(a[0],a[1],a[2],a[3]);let mut rng=R(a[4]as u64);let name=&args[5];
    assert!(m<=2&&budget<=5&&rng.0!=0);
    let mut s0=State{occ:[[0;512];3],moves:Vec::with_capacity(32),recent:[0;128]};
    let mut seen=vec![0u64;1<<21];let mut flow=Report{best:usize::MAX,..Report::default()};
    let st=std::time::Instant::now();
    for _ in 0..count{
        let ix=rng.num(64159);let init=get(&src,ix);let mut s=init.clone();let mut w=None;
        flow.restarts+=1;
        if m>0{
            let Some((p,base))=from_wedge(&s,&mut rng)else{flow.miss+=1;continue};
            s=base;w=Some(p);
            for j in 0..3{
                let mut v=[p[0][j],p[1][j],p[2][j]];v.sort_unstable();flow.types[rank(v[1]as usize)]+=1;
            }
        }
        let goal=if m==0{23}else{21};
        let mut anchor=s.clone();let mut old=0;
        s0.recent=[0;128];
        for z in 0..steps{
            flow.steps+=1;
            if s.len()<goal{
                if let Some(v)=w{return save(&s,v,name)}
                panic!("contradiction to rank 23")
            }
            if (z&255)==0{check(&s,w)}
            let key=hash(&s);
            s0.fill(&s);
            if s.len()==goal{
                old=0;anchor.clone_from(&s);
                flow.tests+=1;
                let mut h=key;
                if let Some(v)=w{h^=hash(&v)}
                let q=&mut seen[(h>>6)as usize&((1<<21)-1)];let mask=1u64<<(h&63);
                if *q&mask==0{
                    flow.distinct+=1;*q|=mask;
                    if m>0{
                        let overlap=s.iter().filter(|t|init.contains(t)).count();
                        flow.best=flow.best.min(overlap);
                        if overlap<=16{flow.far+=1}
                    }
                }
                flow.digest=flow.digest.wrapping_mul(113123)^h;
                if w.is_none(){
                    if let Some((i,j,k,v))=s0.triangle(&s){
                        let mut ordinary=vec![];
                        for (l,&t)in s.iter().enumerate(){if l!=i&&l!=j&&l!=k{ordinary.push(t)}}
                        return save(&ordinary,v,name)
                    }
                }
            }else{old+=1}
            if s.len()>goal{
                let mut short=s.clone();
                if s0.merge(&mut short){
                    s0.clear(&s);s=short;flow.merges+=1;continue
                }
            }
            s0.clear(&s);
            if old>if m==2{2000}else{500}{s.clone_from(&anchor);old=0;continue}
            let n=s0.moves.len();
            let mut ok=false;
            if n>0&&(s.len()>=goal+budget||rng.num(if s.len()==goal{32}else{180})!=0){
                let trial=rng.num(2*n);
                for p in 0..2*n{
                    let t=(trial+p)%(2*n);
                    let(h,i,j)=s0.moves[t/2];
                    let (i,j)=if t&1==0{(i,j)}else{(j,i)};
                    flip(&mut s,h,i,j);
                    let v=hash(&s);
                    if !s0.recent.contains(&v){
                        ok=true;flow.flips+=1;break
                    }
                    flip(&mut s,h,i,j);
                }
            }
            if !ok{
                if s.len()<goal+budget{plus(&mut s,&mut rng);flow.expansions+=1}
                else if s.len()>goal{s.clone_from(&anchor);old=0}
                else{break}
            }
            s0.recent[z%128]=key;
        }
        check(&s,w);
    }
    println!("walk {:?} {:?} {:?}",a,flow,st.elapsed());
}
fn main(){let args:Vec<_>=std::env::args().skip(1).collect();run(&args)}

