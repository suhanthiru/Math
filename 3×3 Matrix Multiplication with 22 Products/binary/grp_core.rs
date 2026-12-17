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
        assert!(sz==17||sz==15);assert!(basis.len()<=51);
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
    fn scan(&self,y:M,g:&Grouping,r:&Rules,st:&mut Stats)->BTreeSet<u64>{self.scan_rank(y,g,r,st,2)}
    fn scan_rank(&self,y:M,g:&Grouping,r:&Rules,st:&mut Stats,want:usize)->BTreeSet<u64>{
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
                    if if want==2{ranktwo(x)}else{
                        assert_eq!(want,1);
                        let mut a=0u128;
                        x!=0 && (0..9).all(|j|{let w=(x>>(9*j))&511;if a==0{a=w}w==0||w==a})
                    }{out.insert(m);}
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

