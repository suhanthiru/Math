//! Heuristic search allowing the center and transverse directions to move.
//! Negative runs have no lower-bound implications.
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


#[derive(Clone,Copy,PartialEq,Eq,Debug)]
struct Cone{c:T,d:T}
impl Cone{
    fn parse(w:W)->Option<Self>{
        let mut c=[0;3];let mut d=[0;3];let mut j=0;
        for h in 0..3{
            let a=w[0][h];let b=w[1][h];let e=w[2][h];
            c[h]=if a==b||a==e{a}else if b==e{b}else{return None};
            d[h]=a^b^e;
            if d[h]==c[h]||d[h]==0||c[h]==0{return None}
        }
        for x in w{
            let mut k=0;
            for h in 0..3{if x[h]==d[h]{k+=1;j|=1<<h}}
            if k!=1{return None}
        }
        if j!=7{return None}
        Some(Self{c,d})
    }
    fn atoms(&self)->W{
        std::array::from_fn(|i|{let mut u=self.c;u[i]=self.d[i];u})
    }
    fn gauge(&mut self,m:usize){
        assert!([0,3,5,6].contains(&m));
        for i in 0..3{if m>>i&1!=0{self.d[i]^=self.c[i]}}
    }
    fn absorb(&mut self,s:&mut Vec<T>)->bool{
        for (i,t)in s.iter().enumerate(){
            for h in 0..3{
                if t[(h+1)%3]==self.c[(h+1)%3]&&t[(h+2)%3]==self.c[(h+2)%3]{
                    self.d[h]^=t[h];s.swap_remove(i);return true
                }
            }
        }
        false
    }
    fn change(&mut self,s:&mut Vec<T>,rng:&mut R)->bool{
        let mut t=*self;
        t.gauge([0,3,5,6][rng.num(4)]);
        let mut all=t.atoms().to_vec();all.extend(s.iter());
        let mut opt=None;let mut count=0;
        for h in 0..3{
            let(k,l)=((h+1)%3,(h+2)%3);
            for j in 1..all.len(){for i in 0..j{
                if all[i][h]!=all[j][h]||all[i][k]==all[j][k]||all[i][l]==all[j][l]{continue}
                for (p,q)in pivots(&all,h,i,j){
                    for (b,&v)in all.iter().enumerate(){
                        if v[h]==p[h]||v[k]!=q[k]||v[l]!=p[l]{continue}
                        let Some(c)=Self::parse([p,q,v])else{continue};
                        if c.c==self.c{continue}
                        count+=1;
                        if rng.num(count)==0{opt=Some((c,i,j,b))}
                    }
                }
            }}
        }
        if let Some((c,i,j,b))=opt{
            s.clear();for(h,t)in all.into_iter().enumerate(){if h!=i&&h!=j&&h!=b{s.push(t)}}
            *self=c;true
        }else{false}
    }
}
/// Every ordinary term matching one center can add either of the two
/// other center factors at the cost of modifying just one derivative.
fn actions(s:&[T],c:&Cone,v:&mut Vec<(usize,usize,usize)>){
    v.clear();
    for (i,x)in s.iter().enumerate(){
        for h in 0..3{if x[h]==c.c[h]{
            v.push((i,(h+1)%3,(h+2)%3));v.push((i,(h+2)%3,(h+1)%3));
        }}
    }
}
fn alter(s:&mut [T],c:&mut Cone,(i,j,k):(usize,usize,usize)){
    s[i][j]^=c.c[j];c.d[k]^=s[i][k]
}
fn good(c:&Cone)->bool{(0..3).all(|h|c.d[h]!=0&&c.d[h]!=c.c[h])}
fn run(args:&[String]){
    let src=std::fs::read("schemes.bin").unwrap();assert_eq!(src.len(),64159*138);
    let a:Vec<usize>=args[..5].iter().map(|x|x.parse().unwrap()).collect();
    let (m,count,steps,budget)=(a[0],a[1],a[2],a[3]);let mut rng=R(a[4]as u64);let name=&args[5];
    assert!((1..=3).contains(&m)&&budget<=5&&rng.0!=0);
    let mut st=State{occ:[[0;512];3],moves:Vec::with_capacity(32),recent:[0;128]};
    let mut seen=vec![0u64;1<<22];let mut flow=Report{best:usize::MAX,..Report::default()};
    let mut shifts=0u64;let mut changes=0u64;
    let timer=std::time::Instant::now();let mut opts=vec![];
    for _ in 0..count{
        let ix=rng.num(64159);let init=get(&src,ix);
        flow.restarts+=1;
        let Some((p,mut s))=from_wedge(&init,&mut rng)else{flow.miss+=1;continue};
        let mut w=Cone::parse(p).unwrap();
        let mut anchor=(s.clone(),w);let mut old=0;
        st.recent=[0;128];
        for z in 0..steps{
            flow.steps+=1;
            while w.absorb(&mut s){
                if !good(&w){break}
            }
            if s.len()<=20{return save(&s,w.atoms(),name)}
            if !good(&w){s.clone_from(&anchor.0);w=anchor.1;continue}
            if z&255==0{check(&s,Some(w.atoms()))}
            let key=hash(&s);
            st.fill(&s);
            if s.len()==21{
                old=0;anchor.0.clone_from(&s);anchor.1=w;
                flow.tests+=1;
                let h=key^hash(&[w.c]);
                let q=&mut seen[(h>>6)as usize&((1<<22)-1)];let mask=1u64<<(h&63);
                if *q&mask==0{
                    flow.distinct+=1;*q|=mask;
                    let overlap=s.iter().filter(|t|init.contains(t)).count();
                    flow.best=flow.best.min(overlap);
                    if overlap<=16{flow.far+=1}
                    for &v in &w.c{flow.types[rank(v as usize)]+=1}
                }
                flow.digest=flow.digest.wrapping_mul(113123)^h;
            }else{old+=1}
            if s.len()>=21{
                let mut short=s.clone();
                if st.merge(&mut short){
                    st.clear(&s);s=short;flow.merges+=1;continue
                }
            }
            // A shift that creates a pair with two equal coordinates
            // yields an immediate reduction. Test every such shift first.
            actions(&s,&w,&mut opts);
            let mut take=None;
            for &(i,j,k) in &opts{
                let l=3-j-k;
                let mk=st.occ[j][(s[i][j]^w.c[j])as usize];
                if mk!=0&&(mk&(st.occ[k][s[i][k]as usize]|st.occ[l][s[i][l]as usize]))!=0{
                    take=Some((i,j,k));break
                }
            }
            st.clear(&s);
            if let Some(t)=take{
                alter(&mut s,&mut w,t);shifts+=1;
                st.fill(&s);
                let mut short=s.clone();assert!(st.merge(&mut short));
                st.clear(&s);s=short;flow.merges+=1;continue
            }
            if old>if m==3{3600}else{650}{s.clone_from(&anchor.0);w=anchor.1;old=0;continue}
            if m>=2&&rng.num(31)==0&&w.change(&mut s,&mut rng){
                changes+=1;check(&s,Some(w.atoms()));continue
            }
            let n=st.moves.len();let mut ok=false;
            if n*2+opts.len()>0&&(s.len()>=21+budget||rng.num(if s.len()==21{42}else{170})!=0){
                let total=2*n+opts.len();
                let trial=rng.num(total);
                for p in 0..total{
                    let t=(trial+p)%total;
                    if t<2*n{
                        let(h,i,j)=st.moves[t/2];
                        let (i,j)=if t&1==0{(i,j)}else{(j,i)};
                        flip(&mut s,h,i,j);
                        if !st.recent.contains(&hash(&s)){ok=true;flow.flips+=1;break}
                        flip(&mut s,h,i,j);
                    }else{
                        let move0=opts[t-2*n];
                        alter(&mut s,&mut w,move0);
                        if good(&w)&&!st.recent.contains(&hash(&s)){ok=true;shifts+=1;break}
                        alter(&mut s,&mut w,move0);
                    }
                }
            }
            if !ok{
                if s.len()<21+budget{plus(&mut s,&mut rng);flow.expansions+=1}
                else if s.len()>21{s.clone_from(&anchor.0);w=anchor.1;old=0}
                else{break}
            }
            st.recent[z%128]=key;
        }
        if s.len()==20{return save(&s,w.atoms(),name)}
        if good(&w){check(&s,Some(w.atoms()))}
    }
    println!("roam {:?} {:?} shifts {} center_changes {} {:?}",a,flow,shifts,changes,timer.elapsed());
}
fn main(){let args:Vec<_>=std::env::args().skip(1).collect();run(&args)}

