//! Affine fibers of grouped optima. A binary projector is an arbitrary
//! splitting of an optimal rank-m matrix into two groups of total cost m.
//! At the next functional, split each of those groups independently.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::collections::BTreeSet;
#[derive(Default,Debug)]
struct Stats{
    starts:u64,systems:u64,solved:u64,tries:u64,adm:u64,seeds:u64,
    roots:u64,survive:u64,seconds:u64,tan:u64,relaxed:u64,success:u64,
    digest:u64,
}
fn mv(x:M,mut r:usize)->usize{
    let mut y=0;
    while r!=0{y^=x>>(9*r.trailing_zeros());r&=r-1}
    (y&511)as usize
}
fn isproj(x:usize,n:usize)->bool{
    let w=(1<<n)-1;
    for i in 0..n{
        let v=(x>>(i*n))&w;
        let mut t=v;let mut z=0;
        while t!=0{z^=x>>(n*t.trailing_zeros()as usize);t&=t-1}
        if z&w!=v{return false}
    }true
}
struct Rules{
    good:[[bool;512];4],forms:Vec<Vec<[usize;5]>>,basis:[usize;7],
}
impl Rules{
    fn new()->Self{
        let basis=[15,17,37,67,136,263,8];
        let mut good=[[false;512];4];
        for n in 1..=3{
            for j in 0..1<<(n*n){good[n][j]=isproj(j,n)}
            assert_eq!(good[n].iter().filter(|&&x|x).count(),[0,2,8,58][n])
        }
        let mut forms=vec![vec![];8];
        for d in 4..=7{
            assert_eq!(span(&basis[..d]).len(),1<<d);
            // RREF with exactly two nonpivot columns.
            for i in 0..d{for j in i+1..d{
                let mut a=[0;5];let mut bits=vec![];
                for (k,p)in (0..d).filter(|&h|h!=i&&h!=j).enumerate(){
                    a[k]=1<<p;
                    if i>p{bits.push((k,1<<i))}
                    if j>p{bits.push((k,1<<j))}
                }
                for m in 0usize..1<<bits.len(){
                    let mut row=a;
                    for (b,&(k,j))in bits.iter().enumerate(){if m>>b&1!=0{row[k]^=j}}
                    forms[d].push(row)
                }
            }}
            assert_eq!(forms[d].len(),[35,155,651,2667][d-4])
        }
        Rules{good,forms,basis}
    }
}
#[derive(Clone)]
struct Group{len:usize, list:[Pair;3]}
impl Group{
    fn matrix(&self)->M{
        self.list[..self.len].iter().fold(0,|x,&(b,c)|x^atom(b,c))
    }
    fn rank_factor(x:M)->Group{
        assert_ne!(x,0);
        let mut list=[(0,0);3];let mut n=0;
        let mut map=[0usize;8];
        for t in 0..9{
            let v=((x>>(9*t))&511)as usize;if v==0{continue}
            let k=if let Some(j)=map[..1<<n].iter().position(|&a|a==v){j}else{
                assert!(n<3);list[n].0=v;
                for j in 0..1<<n{map[j+(1<<n)]=map[j]^v}
                n+=1;1<<(n-1)
            };
            for j in 0..n{if k>>j&1!=0{list[j].1|=1<<t}}
        }
        let s=Group{len:n,list};assert_eq!(s.matrix(),x);s
    }
}
struct Grouping{
    g:Vec<Group>,basis:Vec<M>,ax:Vec<(usize,usize)>,bc:Vec<Pair>,
}
impl Grouping{
    fn new(mut g:Vec<Group>)->Self{
        g.sort_by_key(|u|3-u.len);
        let mut basis=vec![];let mut ax=vec![];let mut bc=vec![];
        let mut sz=0;
        for r in &g{
            if r.len>1{ax.push((basis.len(),r.len))}
            sz+=r.len;
            for i in 0..r.len{for j in 0..r.len{
                let (b,c)=(r.list[i].0,r.list[j].1);
                basis.push(atom(b,c));bc.push((b,c))
            }}
        }
        assert_eq!(sz,17);assert!(basis.len()<=51);
        Self{g,basis,ax,bc}
    }
    fn initial(s:&[Term])->Self{
        let mut g=vec![];let mut a=0;
        while a<s.len(){
            let mut i=a+1;while i<s.len()&&s[i][0]==s[a][0]{i+=1}
            let mut r=Group{len:i-a,list:[(0,0);3]};
            for k in a..i{r.list[k-a]=(s[k][1],s[k][2])}
            assert_eq!(Group::rank_factor(r.matrix()).len,r.len);
            g.push(r);a=i
        }
        Self::new(g)
    }
    #[inline]
    fn allowed(&self,m:u64,r:&Rules)->bool{
        for &(offset,n) in &self.ax{
            if !r.good[n][((m>>offset)&((1<<(n*n))-1))as usize]{return false}
        }true
    }
    fn value(&self,mut m:u64)->M{
        let mut x=0;
        while m!=0{x^=self.basis[m.trailing_zeros()as usize];m&=m-1}
        x
    }
    fn refine(&self,m:u64)->Self{
        let mut g=vec![];let mut h=0;
        for r in &self.g{
            let n=r.len*r.len;
            let a=self.value(m&(((1<<n)-1)<<h));
            let b=r.matrix()^a;
            for x in [a,b]{if x!=0{g.push(Group::rank_factor(x))}}
            h+=n
        }
        Self::new(g)
    }
}
fn rref(cols:&[M],goal:M)->Option<(u64,Vec<u64>)>{
    let mut e=[(0,0u64);81];let mut ker=vec![];
    for (i,&x) in cols.iter().chain(std::iter::once(&goal)).enumerate(){
        let mut y=x;let mut z=1u64<<i;
        while y!=0{
            let j=y.trailing_zeros()as usize;
            if e[j].0==0{e[j]=(y,z);break}
            y^=e[j].0;z^=e[j].1
        }
        if y==0{
            if i==cols.len(){return Some((z^(1u64<<i),ker))}
            ker.push(z)
        }
    }
    None
}
struct Linear{
    // Projection to a (d-2)-space in the 9-dimensional C dual.
    e:[u128;45],ker:Vec<u64>,test:[usize;5],
}
struct Engine{rows:Vec<Linear>,dim:usize}
impl Engine{
    fn new(g:&Grouping,r:&Rules)->Self{
        let dim=match g.basis.len(){0..=20=>4,21..=28=>5,29..=37=>6,_=>7};
        let n=9*(dim-2);
        let mut values=vec![[0u16;51];1<<dim];
        for (j,&(b,c))in g.bc.iter().enumerate(){
            for t in 0..dim{
                let v=if parity(r.basis[t]&c){b as u16}else{0};
                for k in 0..1<<t{values[(1<<t)+k][j]=values[k][j]^v}
            }
        }
        let mut rows=Vec::with_capacity(r.forms[dim].len());
        for &test in &r.forms[dim]{
            let mut z=Linear{e:[0;45],ker:vec![],test};
            for i in 0..g.basis.len(){
                let mut v=1u128<<(n+i);
                for h in 0..dim-2{v|=(values[test[h]][i]as u128)<<(9*h)}
                loop{
                    let j=v.trailing_zeros()as usize;
                    if j>=n{z.ker.push((v>>n)as u64);break}
                    if z.e[j]==0{z.e[j]=v;break}
                    v^=z.e[j]
                }
            }
            rows.push(z)
        }
        Self{rows,dim}
    }
    fn scan(&self,y:M,g:&Grouping,r:&Rules,st:&mut Stats)->BTreeSet<u64>{
        let mut out=BTreeSet::new();let mut vals=[0u128;128];
        for t in 0..self.dim{
            let x=mv(y,r.basis[t])as u128;
            for j in 0..1<<t{vals[j+(1<<t)]=vals[j]^x}
        }
        let n=9*(self.dim-2);
        st.systems+=self.rows.len()as u64;
        'plane:for p in &self.rows{
            let mut v=0u128;
            for j in 0..self.dim-2{v|=vals[p.test[j]]<<(9*j)}
            while v&((1u128<<n)-1)!=0{
                let w=p.e[v.trailing_zeros()as usize];
                if w==0{continue 'plane}
                v^=w
            }
            st.solved+=1;
            let mut m=(v>>n)as u64;
            st.tries+=1u64<<p.ker.len();
            for i in 0usize..1<<p.ker.len(){
                if i!=0{m^=p.ker[i.trailing_zeros()as usize]}
                if g.allowed(m,r){
                    st.adm+=1;
                    let x=y^g.value(m);
                    if ranktwo(x){out.insert(m);}
                }
            }
        }
        out
    }
}
#[inline]
fn proj(m:M,b:usize,c:usize)->M{
    let i=b.trailing_zeros();let mut v=m;
    for k in 0..9{
        if m>>(9*k+i)&1!=0{v^=(b as M)<<(9*k)}
    }
    let y=(v>>(9*c.trailing_zeros()))&511;
    v^atom(y as usize,c)
}
fn tangent(g:&Grouping,r:&Rules,goal:M,chosen:Pair,candidates:&[Pair],st:&mut Stats)->Option<u64>{
    let (b,c)=chosen;
    let mut cols=g.basis.iter().map(|&m|proj(m,b,c)).collect::<Vec<_>>();
    for &(u,v)in candidates{if (u,v)!=chosen{cols.push(proj(atom(u,v),b,c))}}
    st.tan+=1;
    let (mut x,ker)=rref(&cols,proj(goal,b,c))?;
    st.relaxed+=1;
    for j in 0usize..1<<ker.len(){
        if j!=0{x^=ker[j.trailing_zeros()as usize]}
        if g.allowed(x,r){
            st.success+=1;
            return Some(x)
        }
    }
    None
}
fn run(s:&[Term],v:[usize;3],z:[M;8],r:&Rules,st:&mut Stats,pass:usize)->bool{
    st.starts+=1;
    let g=Grouping::initial(s);
    let p=Engine::new(&g,r);
    let masks=p.scan(z[4],&g,r,st);
    st.roots+=masks.len()as u64;if masks.is_empty(){return false}
    st.survive+=1;
    if pass<=1{return false}
    for m in masks{
        let x=z[4]^g.value(m);
        st.digest=st.digest.wrapping_mul(0x8348471d)^m;
        let h=g.refine(m);let q=Engine::new(&h,r);
        for t in 1..4{
            let k=(1..4).find(|&i|!parity(i&t)).unwrap();
            let y=(1..4).find(|&i|parity(i&k)).unwrap();
            let point=(0..3).fold(0,|j,i|j^(v[i]*((k>>i)&1)));
            for (a,b)in splits(x){
                for (i,j)in [(a,b),(b,a)]{
                    let wish=z[t]^atom(i.0,i.1);
                    let ms=q.scan(wish,&h,r,st);
                    st.seconds+=ms.len()as u64;
                    if pass<=2{continue}
                    for n in ms{
                        let w=wish^h.value(n);let u=h.refine(n);
                        for (l,d)in splits(w){
                            let pairs=[i,j,l,d];
                            for &choice in &pairs{
                                if let Some(last)=tangent(&u,r,z[y],choice,&pairs,st){
                                    println!("HIT {} point {} tag {} m {} n {} chosen {:?} pairs {:?} last {}",st.starts,point,t,m,n,choice,pairs,last);
                                    return true
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}
fn main(){
    let a=std::env::args().skip(1).collect::<Vec<_>>();
    let id=a[0].parse::<usize>().unwrap();
    assert!([414,416,428].contains(&id));
    let limit=a[2].parse::<usize>().unwrap();
    let pass=a[3].parse::<usize>().unwrap();
    let r=Rules::new();
    let (_,lb,b)=table()[id].clone();assert_eq!(lb,17);
    let w=reduce(&(1..512).filter(|&x|b.iter().all(|&y|!parity(x&y))).collect::<Vec<_>>());
    assert_eq!(w.len(),3);let v=[w[0],w[1],w[2]];
    assert_eq!(v,match id{414=>[1,2,80],416=>[1,2,96],428=>[1,16,96],_=>unreachable!()});
    // The only line in this three-space with at least two rank-one
    // points is spanned by the first two entries.
    for z in 1..8{
        let l=(1..8).filter(|&j|!parity(z&j)&&rank((0..3).fold(0,|x,k|x^(((j>>k)&1)*v[k])))==1).count();
        assert_eq!(z==4,l>=2)
    }
    let funcs=(0..512).map(|f|v.iter().enumerate().map(|(i,&p)|(parity(f&p)as usize)<<i).sum::<usize>()).collect::<Vec<_>>();
    let z=std::array::from_fn(|j|target(funcs.iter().position(|&i|i==j).unwrap()));
    let raw=std::fs::read(&a[1]).unwrap();assert_eq!(raw.len()%102,0);
    let mut st=Stats::default();let time=std::time::Instant::now();
    for row in raw.chunks_exact(102).take(limit){
        let s=row.chunks_exact(6).map(|u|std::array::from_fn(|i|u16::from_le_bytes([u[2*i],u[2*i+1]])as usize)).collect::<Vec<Term>>();
        assert_eq!(s.len(),17);assert!(s.windows(2).all(|x|x[0][0]<=x[1][0]));
        assert!(s.iter().all(|t|t.iter().all(|&x|x>0&&x<512)));
        for &x in &b{assert_eq!(residual(&s,x),0)}
        if run(&s,v,z,&r,&mut st,pass){return}
        if st.starts%4096==0{println!("{} {:?} {:?}",id,st,time.elapsed())}
    }
    println!("{} {:?} {:?}",id,st,time.elapsed());
}
