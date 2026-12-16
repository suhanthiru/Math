//! Row-image dimension 16 and an optimal rectangular subspace.
//! Restore the entire tensor from reduced exterior paired sets.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::io::Write;
#[derive(Default,Debug,Clone)]
struct Census{
    sets:u64,dirs:u64,projs:u64,consistent:u64,assignments:u64,
    matchable:u64,full:u64,flips:u64,hash:u64,
}
struct Seed{
    n:usize, k:usize,h:Vec<usize>,s:Vec<Term>,d:[usize;2],
}
fn add(e:&mut [usize;9],mut x:usize)->bool{
    while x!=0{
        let j=x.trailing_zeros()as usize;if e[j]==0{e[j]=x;return true}
        x^=e[j];
    }false
}
fn packed(v:usize)->usize{(v&1)|((v&2)<<2)|((v&4)<<4)}
fn top(r:usize,d:usize)->usize{r*(d&1)|((r<<3)*(d>>1&1))|((r<<6)*(d>>2&1))}
impl Seed{
    fn new(a:&[usize])->Self{
        let n=a[1];let k=n-16;assert!((1..=2).contains(&k));
        let mut d=[0;2];d[..k].copy_from_slice(&a[3..3+k]);
        assert!(d[0]!=0&&d[1]!=d[0]);
        let s=a[3+k..].chunks_exact(3).map(|x|[x[0],x[1],x[2]]).collect::<Vec<_>>();
        assert_eq!(s.len(),n);
        let mut p=[0u128;81];let mut rank=0;
        let mut e=[0;9];let mut h=vec![];let mut test=[0u128;2];
        for (i,&[x,b,c])in s.iter().enumerate(){
            assert!(x>0&&x<512&&x&7==0&&b>0&&b<512&&c<512&&c&73==0);
            let mut v=atom(x,b);
            for l in 0..k{if d[l]>>i&1!=0{test[l]^=v}}
            if (d[0]|d[1])>>i&1!=0&&add(&mut e,b){h.push(b)}
            while v!=0{
                let j=v.trailing_zeros()as usize;
                if p[j]==0{p[j]=v;rank+=1;break}
                v^=p[j]
            }
        }
        assert_eq!(rank,16);assert_eq!(test,[0;2]);
        assert_eq!(a[2],h.len());
        assert!(h.len()>=n-14&&h.len()<=4);
        for j in 3..9{assert_eq!(residual(&s,1<<j),0)}
        Seed{s,n,k,h,d}
    }
}
fn dual(h:&[usize],d:&[usize])->Vec<Vec<usize>>{
    let mut v=vec![vec![];h.len()];
    for i in 1..1<<(3*d.len()){
        let u=(0..d.len()).fold(0,|x,j|x^top(d[j],i>>(3*j)&7));
        let key=h.iter().enumerate().fold(0,|x,(j,&b)|x|((parity(b&u)as usize)<<j));
        if key.count_ones()==1{v[key.trailing_zeros()as usize].push(i)}
    }
    v
}
fn spaces(g:&[usize],r:usize)->Vec<Vec<usize>>{
    if r==g.len(){return vec![g.to_vec()]}
    assert_eq!((r,g.len()),(3,4));
    let mut a=vec![];
    for i in 1usize..16{
        let p=i.trailing_zeros()as usize;
        let b=(0..4).filter(|&j|j!=p).map(|j|g[j]^(((i>>j)&1)*g[p])).collect();
        a.push(b)
    }a
}
struct System{p:[u128;66],n:usize}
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
fn restore(s:&Seed,h:&[usize],d:&[usize],lin:&[usize],stat:&mut Census,full:bool)->bool{
    stat.projs+=1;
    let n=s.n;let k=s.k;
    let mut eq=System{p:[0;66],n:3*n+6*k};
    let mut vals=[[0;3];2];
    for u in 0..k{for j in 0..3{
        let e=h.iter().zip(lin).fold(0,|v,(&x,&m)|v^(((m>>(u*3+j))&1)*x));
        vals[u][j]=e;
        for r in 0..9{
            let mut row=0;
            let mut m=s.d[u];
            while m!=0{
                let i=m.trailing_zeros()as usize;m&=m-1;
                if s.s[i][1]>>r&1!=0{row|=1u128<<(j*n+i)}
            }
            if !eq.put(row,e>>r&1!=0){return false}
        }
    }}
    // Add column zero to either of the other columns by a shear.
    // For k=2 this gives just one simultaneous change in y_0 and y_1
    // per output column. Normalize at a pivot of d_0 only.
    for j in 0..2{assert!(eq.put(1u128<<(3*n+2*d[0].trailing_zeros()as usize+j),false))}
    for (l,&v)in lin.iter().enumerate(){
        let f=(0..k).fold(0,|x,j|x^top(d[j],v>>(3*j)&7));
        for (z,&u)in h.iter().enumerate(){assert_eq!(parity(f&u),l==z)}
        for r in 0..6{
            let c=r+r/2+1;
            let mut row=0u128;
            for (i,&[_,b,w])in s.s.iter().enumerate(){
                if parity(f&b)&&w>>c&1!=0{row|=1u128<<i}
            }
            for j in 0..3{
                let mut p=row<<(j*n);
                for u in 0..k{
                    assert_eq!(parity(f&vals[u][j]),v>>(3*u+j)&1!=0);
                    if v>>(3*u+j)&1!=0{p|=1u128<<(3*n+6*u+r)}
                }
                if !eq.put(p,false){return false}
            }
        }
    }
    stat.consistent+=1;
    let(mut seed,ker)=eq.solve();
    stat.assignments+=1u64<<ker.len();
    if !full{return false}
    for i in 0usize..1<<ker.len(){
        if i!=0{seed^=ker[i.trailing_zeros()as usize]}
        if finish(s,d,seed,stat){return true}
    }
    false
}
fn solve(s:&Seed,stat:&mut Census,full:bool)->bool{
    stat.sets+=1;
    for h in spaces(&s.h,s.n-14){
        for x in 1..8{for y in 0..8{
            if (s.k==1)!=(y==0)||x==y{continue}
            let dirs=[x,y];let d=&dirs[..s.k];
            let l=dual(&h,d);if l.iter().any(|u|u.is_empty()){continue}
            stat.dirs+=1;
            let mut m=vec![0;h.len()];
            for j in 0..l.iter().map(|u|u.len()).product::<usize>(){
                let mut p=j;
                for k in 0..l.len(){m[k]=l[k][p%l[k].len()];p/=l[k].len()}
                if restore(s,&h,d,&m,stat,full){return true}
            }
        }}
    }false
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
        let mut y=packed(d[u]);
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
    assert_eq!(basis.len(),23-n);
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
    let src=std::fs::read_to_string(&args[1]).unwrap();
    let full=args[2]=="1";let mut out=std::fs::File::create(&args[3]).unwrap();
    let mut bins:[Census;4]=std::array::from_fn(|_|Census::default());
    for(i,line)in src.lines().enumerate(){
        let a=line.split_whitespace().map(|u|u.parse::<usize>().unwrap()).collect::<Vec<_>>();
        let slot=a[0]*2+a[1]-17;
        let s=Seed::new(&a);
        if solve(&s,&mut bins[slot],full){println!("in #{} {:?}",i,a);return}
        writeln!(&mut out,"{} {} {:?}",i,slot,bins[slot]).unwrap();
    }
    for(i,c)in bins.iter().enumerate(){println!("{} {} {:?}",i/2,17+i%2,c)}
    println!("done full={}",full)
}

