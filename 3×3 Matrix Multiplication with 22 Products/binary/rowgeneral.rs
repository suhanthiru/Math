//! General row restoration with a k+2-dimensional subspace of the left annihilator.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::io::Write;
static EMIT:std::sync::OnceLock<std::sync::Mutex<std::io::BufWriter<std::fs::File>>>=std::sync::OnceLock::new();
#[derive(Default,Debug,Clone)]
struct Census{
    sets:u64,dirs:u64,projs:u64,consistent:u64,assignments:u64,
    matchable:u64,full:u64,flips:u64,hash:u64,
}

struct Seed{n:usize,k:usize,h:Vec<usize>,s:Vec<Term>,d:[usize;5],support:usize,ev:[usize;512]}
fn packed(r:usize,d:usize)->usize{(r*(d&1))|((r<<3)*(d>>1&1))|((r<<6)*(d>>2&1))}
fn gram(h:&[usize],q:usize)->usize{
    h.iter().enumerate().fold(0,|v,(i,&b)|v|((parity(q&b)as usize)<<i))
}
impl Seed{
    fn new(line:&str)->Self{
        let a=line.split_whitespace().map(|x|x.parse::<usize>().unwrap()).collect::<Vec<_>>();
        let n=a[1];let k=n-16;let g=k+2;
        assert!((1..=5).contains(&k));
        let mut d=[0;5];d[..k].copy_from_slice(&a[3..3+k]);
        assert_eq!(span(&d[..k]).len(),1<<k);
        let support=d.iter().fold(0,|v,x|v|x);
        let s=a[3+k..].chunks_exact(3).map(|v|[v[0],v[1],v[2]]).collect::<Vec<_>>();
        assert_eq!(s.len(),n);
        let mut p=[0u128;81];let mut rank=0;let mut h=vec![];
        let mut ev=[usize::MAX;512];ev[0]=0;
        let mut test=[0u128;5];
        for (i,&[x,b,c]) in s.iter().enumerate(){
            assert!(x>0&&x<512&&x&7==0&&b>0&&b<512&&c<512&&c&73==0);
            let mut v=atom(x,b);
            for l in 0..k{if d[l]>>i&1!=0{test[l]^=v}}
            if support>>i&1!=0&&ev[b]==usize::MAX{
                for z in span(&h){ev[z^b]=(1<<h.len())|ev[z]}
                h.push(b);
            }
            while v!=0{
                let j=v.trailing_zeros()as usize;
                if p[j]==0{p[j]=v;rank+=1;break}
                v^=p[j]
            }
        }
        assert_eq!(rank,16);assert_eq!(test,[0;5]);
        for z in span(&h){assert_eq!(z,h.iter().enumerate().fold(0,|v,(j,&x)|v^((ev[z]>>j&1)*x)))}
        assert_eq!(a[2],h.len());assert!(g<=h.len()&&h.len()<=9);
        for j in 3..9{assert_eq!(residual(&s,1<<j),0)}
        Seed{n,k,h,s,d,support,ev}
    }
    fn left(&self,psi:&[usize])->Vec<usize>{
        psi.iter().map(|&q|{
            self.s.iter().enumerate().fold(0,|v,(i,&[_,b,_])|{
                v|((parity(self.ev[b]&q)as usize)<<i)
            })&self.support
        }).collect()
    }
}
fn spaces(n:usize,m:usize)->Vec<Vec<usize>>{
    fn go(n:usize,m:usize,pos:usize,free:&mut Vec<usize>,v:&mut Vec<usize>,out:&mut Vec<Vec<usize>>){
        if v.len()==m{out.push(v.clone());return}
        if n-pos+v.len()<m{return}
        for j in 0..free.len(){
            v.push(free[j]|1<<pos);
            go(n,m,pos+1,free,v,out);
            v.pop();
        }
        if n-pos+v.len()>m{
            let z=free.len();
            for j in 0..z{free.push(free[j]|1<<pos)}
            go(n,m,pos+1,free,v,out);free.truncate(z);
        }
    }
    let mut r=vec![];go(n,m,0,&mut vec![0],&mut vec![],&mut r);r
}
struct System{p:[u128;96],n:usize}
impl System{
    fn put(&mut self,mut x:u128,rhs:bool)->bool{
        if rhs{x|=1<<self.n}
        while x!=0{
            let j=x.trailing_zeros()as usize;
            if j==self.n{return false}
            if self.p[j]==0{self.p[j]=x;return true}
            x^=self.p[j]
        }true
    }
    fn solve(&self)->(u128,Vec<u128>){
        let fill=|mut m:u128|{
            for i in (0..self.n).rev(){
                if (m&self.p[i]).count_ones()&1!=0{m|=1<<i}
            }
            m&((1u128<<self.n)-1)
        };
        let x=fill(1<<self.n);
        let k=(0..self.n).filter(|&i|self.p[i]==0).map(|i|fill(1<<i)).collect();
        (x,k)
    }
}

fn packed_single(d:usize)->usize{(d&1)|((d&2)<<2)|((d&4)<<4)}
fn restore(s:&Seed,d:&[usize],a:&[usize],phi:u128,st:&mut Census,full:bool)->bool{
    st.projs+=1;
    let (n,k)=(s.n,s.k);
    let mut eq=System{p:[0;96],n:3*n+6*k};
    let first=d.iter().position(|&x|x!=0).unwrap();
    for j in 0..2{assert!(eq.put(1u128<<(3*n+6*first+2*d[first].trailing_zeros()as usize+j),false))}
    for l in 0..k+2{
        let w=(phi>>(3*l*k))as usize&((1<<(3*k))-1);
        let f=(0..k).fold(0,|x,j|x^packed(d[j],w>>(3*j)&7));
        let v=s.s.iter().enumerate().fold(0,|x,(i,t)|x|((parity(t[1]&f)as usize)<<i));
        assert_eq!(v&s.support,a[l]);
        for u in 0..k{
            for j in 0..3{
                if !eq.put(((v&s.d[u])as u128)<<(j*n),w>>(3*u+j)&1!=0){return false}
            }
        }
        for r in 0..6{
            let c=r+r/2+1;
            let mut row=0u128;
            for (i,&[_,_,z])in s.s.iter().enumerate(){
                if v>>i&1!=0&&z>>c&1!=0{row|=1u128<<i}
            }
            for j in 0..3{
                let mut p=row<<(j*n);
                for u in 0..k{if w>>(3*u+j)&1!=0{p|=1u128<<(3*n+6*u+r)}}
                if !eq.put(p,false){return false}
            }
        }
    }
    st.consistent+=1;
    let(mut seed,ker)=eq.solve();assert!(ker.len()<60);
    st.assignments+=1u64<<ker.len();
    if !full{return false}
    for i in 0usize..1<<ker.len(){
        if i!=0{seed^=ker[i.trailing_zeros()as usize]}
        if finish(s,d,seed,st){return true}
    }
    false
}
struct Filter{col:Vec<(u64,u128)>,rhs:u64,a:Vec<usize>}
impl Filter{
    fn new(s:&Seed,psi:&[usize])->Self{
        let k=s.k;let h=s.h.len();
        let a=s.left(psi);let mut col=vec![];
        for i in 0..s.n{
            if s.support>>i&1==0{continue}
            let mut out=0u128;let mut mask=0u64;
            for l in 0..k+2{
                if a[l]>>i&1==0{continue}
                mask|=1u64<<(l*h);
                for u in 0..k{if s.d[u]>>i&1!=0{out|=1u128<<(3*(u+l*k))}}
            }
            if out!=0{col.push((i as u64|mask<<8,out))}
        }
        let rhs=psi.iter().enumerate().map(|(l,&v)|(v as u64)<<(h*l)).sum();
        Self{col,rhs,a}
    }
    fn check(&self,s:&Seed,d:&[usize],prod:&[[u64;3];24],st:&mut Census,full:bool)->bool{
        let mut piv=[(0u64,0u128);64];let mut ker=[0u128;128];let mut km=0u128;
        for &(m,y)in &self.col{
            for j in 0..3{
                let mut v=(m>>8)*prod[(m&255)as usize][j];let mut w=y<<j;
                while v!=0{
                    let i=v.trailing_zeros()as usize;
                    let (p,a)=piv[i];
                    if p==0{piv[i]=(v,w);w=0;break}
                    v^=p;w^=a
                }
                while w!=0{
                    let i=w.trailing_zeros()as usize;
                    if ker[i]==0{ker[i]=w;km|=1<<i;break}
                    w^=ker[i]
                }
            }
        }
        let mut v=self.rhs;let mut p=0;
        while v!=0{
            let (z,a)=piv[v.trailing_zeros()as usize];
            if z==0{return false}
            v^=z;p^=a
        }
        let mut w=[0;128];let mut n=0;
        while km!=0{
            w[n]=ker[km.trailing_zeros()as usize];n+=1;km&=km-1;
        }
        assert!(n<40);
        for i in 0usize..1<<n{
            if i!=0{p^=w[i.trailing_zeros()as usize]}
            if restore(s,d,&self.a,p,st,full){return true}
        }
        false
    }
}
fn solve(s:&Seed,st:&mut Census,full:bool)->bool{
    let k=s.k;st.sets+=1;assert!(k<=5&&s.h.len()<=8);
    let fs=spaces(s.h.len(),k+2).iter().map(|v|Filter::new(s,v)).collect::<Vec<_>>();
    let mut cnt=0;
    for i in 1usize..1<<(3*k){
        let d=(0..k).map(|u|i>>(3*u)&7).collect::<Vec<_>>();
        let mut union=0u16;for x in span(&d){union|=1<<x}
        if (union.count_ones().ilog2()as usize)*3<k+2{continue}
        cnt+=1;
        let mut im=[0u64;54];
        let mut prod=[[0u64;3];24];
        let mut rank=0;
        let mut hd=[[0u64;3];8];
        for x in 1..8{for j in 0..3{hd[x][j]=gram(&s.h,packed(x,1<<j))as u64}}
        for &z in &d{
            for &a in &hd[z]{
                let mut x=a;
                while x!=0{
                    let t=x.trailing_zeros()as usize;
                    if im[t]==0{im[t]=x;rank+=1;break}
                    x^=im[t]
                }
            }
        }
        if rank<k+2{continue}
        st.dirs+=1;
        for i in 0..s.n{
            if s.support>>i&1!=0{
                let c=(0..k).fold(0,|z,u|z^(s.d[u]>>i&1)*d[u]);
                prod[i]=hd[c];
            }
        }
        for f in &fs{if f.check(s,&d,&prod,st,full){return true}}
    }
    assert_eq!(cnt,[0,7,42,462,3990,26040][k]);
    false
}
fn replay_flips(v:&mut[Term],n:usize,st:&mut Census)->bool{
    validate(v);
    st.full+=1;
    let mut moves=vec![];
    for i in n..v.len(){for j in 0..n{
        if v[i][1]==v[j][1]{moves.push((i,j))}
    }}
    for k in 0usize..1<<moves.len(){
        if k!=0{
            let(i,j)=moves[k.trailing_zeros()as usize];
            v[i][0]^=v[j][0];v[j][2]^=v[i][2];
        }
        validate(v);
        st.flips+=1;
        if let Some(file)=EMIT.get(){
            let mut fp=file.lock().unwrap();for t in v.iter(){for &x in t{fp.write_all(&(x as u16).to_le_bytes()).unwrap()}}
        }
        st.hash=st.hash.rotate_left(9)^v.iter().fold(0u64,|a,&[x,y,z]|a.wrapping_mul(1000003)^((x|(y<<9)|(z<<18))as u64));
        if has_w(v){validate(v);println!("HIT {:?}",v);return true}
    }
    false
}
fn search(g:&[(usize,usize,usize)],i:usize,p:&mut[(usize,usize);27],u:&mut Vec<Term>,n:usize,cols:&[usize;9],st:&mut Census)->bool{
    if u.len()==23{
        let mut v=u.clone();
        for (l,&a)in cols.iter().enumerate(){
            let(mut r,mut z)=(a,0usize);
            while r!=0{
                let (t,b)=p[r.trailing_zeros()as usize];
                assert_ne!(t,0);
                r^=t;z^=b;
            }
            while z!=0{
                let j=z.trailing_zeros()as usize;z&=z-1;
                v[n+j][1]|=1<<l;
            }
        }
        return replay_flips(&mut v,n,st)
    }
    for j in i..(g.len()+u.len()).saturating_sub(22){
        let (mut x,a,c)=g[j];let mut z=1usize<<(u.len()-n);
        while x!=0{
            let r=x.trailing_zeros()as usize;
            if p[r].0==0{
                p[r]=(x,z);
                u.push([a,0,c]);
                if search(g,j+1,p,u,n,cols,st){return true}
                u.pop();p[r]=(0,0);break
            }
            x^=p[r].0;z^=p[r].1;
        }
    }
    false
}
fn finish(s:&Seed,d:&[usize],seed:u128,st:&mut Census)->bool{
    let n=s.n;let mut v=s.s.clone();
    for u in 0..s.k{
        let mut y=packed_single(d[u]);
        for r in 0..6{y|=((seed>>(3*n+6*u+r))as usize&1)<<(r+r/2+1)}
        for i in 0..n{if s.d[u]>>i&1!=0{v[i][2]^=y}}
    }
    let mut cols=std::array::from_fn::<usize,9,_>(|b|1<<(9*(b/3)+3*(b%3)));
    for (i,t) in v.iter_mut().enumerate(){
        if t[2]==0{return false}
        let mut x=0;
        for j in 0..3{
            if seed>>(j*n+i)&1!=0{
                t[0]|=1<<j;x|=t[2]<<(9*j)
            }
        }
        let mut y=t[1];while y!=0{cols[y.trailing_zeros()as usize]^=x;y&=y-1}
    }
    let mut p=[0;27];let mut basis=vec![];
    for &q in &cols{
        let mut x=q;
        while x!=0{
            let j=x.trailing_zeros()as usize;
            if p[j]==0{p[j]=x;basis.push(x);break}
            x^=p[j]
        }
    }
    assert_eq!(basis.len(),23-n,"unclassified at d={:?}, seed={}, v={:?}",d,seed,v);
    let mut g=vec![];
    for x in span(&basis){
        if x==0{continue}
        let (a,b,c)=(x&511,x>>9&511,x>>18);
        let y=a|b|c;
        if (a==0||a==y)&&(b==0||b==y)&&(c==0||c==y){
            g.push((x,(a!=0)as usize|(((b!=0)as usize)<<1)|(((c!=0)as usize)<<2),y));
        }
    }
    if g.len()<23-n{return false}
    st.matchable+=1;
    search(&g,0,&mut[(0,0);27],&mut v,n,&cols,st)
}

fn main(){
    let args:Vec<_>=std::env::args().collect();
    if args.len()>4{EMIT.set(std::sync::Mutex::new(std::io::BufWriter::new(std::fs::File::create(&args[4]).unwrap()))).unwrap()}
    let src=std::fs::read_to_string(&args[1]).unwrap();
    let full=args[2]=="1";let mut out=std::fs::File::create(&args[3]).unwrap();
    let mut stat=Census::default();
    let start=std::time::Instant::now();
    for(i,line)in src.lines().enumerate(){
        let s=Seed::new(line);
        if solve(&s,&mut stat,full){println!("HIT in #{}",i);return}
        writeln!(&mut out,"{} {} {} {:?}",i,s.n,s.h.len(),stat).unwrap();
    }
    if let Some(file)=EMIT.get(){file.lock().unwrap().flush().unwrap()}
    println!("done full={} {:?} {:.3}",full,stat,start.elapsed().as_secs_f64());
}

