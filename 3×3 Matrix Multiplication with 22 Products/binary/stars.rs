//! Four compatible rank-three or rank-two fibers in a three-space
//! after projection by the first center. The six terms are indexed
//! by the unordered pairs of active forms.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
include!("starbase.rs");
use std::collections::{HashMap,HashSet};
use std::io::Write;
#[derive(Clone,Copy,Debug)]
struct Root{p:[usize;5],m:M}
impl Root{
    fn ok(&self,y:&Root)->bool{
        (0..5).all(|i|mul(self.p[i],y.p[i])==mul(y.p[i],self.p[i]))
    }
}
fn rankone(m:M)->Option<Pair>{
    if m==0{return None}
    let b=(m>>(9*(m.trailing_zeros()/9))&511)as usize;
    let mut c=0;
    for j in 0..9{
        let y=(m>>(9*j)&511)as usize;
        if y==b{c|=1<<j}else if y!=0{return None}
    }
    Some((b,c))
}
fn rm(m:M)->Vec<Pair>{
    let xs=reduce(&(0..9).map(|j|(m>>(9*j)&511)as usize).collect::<Vec<_>>());
    assert_eq!(xs.len(),3);
    let mut ys=[0;3];let mut b=[0usize;8];
    for j in 1..8{b[j]=b[j&(j-1)]^xs[j.trailing_zeros()as usize]}
    for i in 0..9{
        let z=(m>>(9*i)&511)as usize;
        let j=b.iter().position(|&v|v==z).unwrap();
        for k in 0..3{ys[k]|=(j>>k&1)<<i}
    }
    let mut out=vec![];
    for i in 1..8{for j in 1..8{
        let c=(0..3).fold(0,|x,h|x^((j>>h&1)*ys[h]));
        let ok=parity(i&j);
        assert_eq!(ok,ranktwo(m^atom(b[i],c)));
        if ok{out.push((b[i],c))}
    }}
    assert_eq!(out.len(),28);out
}
struct Bank{
    reps:Vec<Root>,all:Vec<Root>,two:Vec<usize>,rem:HashMap<Pair,Vec<usize>>,
}
impl Bank{
    fn new()->Self{Bank{reps:vec![],all:vec![],two:vec![],rem:HashMap::new()}}
    fn push(&mut self,r:Root){
        let j=self.all.len();self.all.push(r);
        match small(r.m){
            2=>self.two.push(j),
            3=>for p in rm(r.m){self.rem.entry(p).or_default().push(j)},
            _=>panic!()
        }
    }
}
fn load(id:usize,g:&Geom)->[Bank;16]{
    let data=std::fs::read(format!("tr{}.sta",id)).unwrap();
    assert_eq!(data.len()%12,0);
    let mut b=std::array::from_fn(|_|Bank::new());let gs=gl();
    let ops:Vec<[usize;512]>=gs.iter().map(|&x|{
        let y=*gs.iter().find(|&&q|mul(q,x)==273).unwrap();
        std::array::from_fn(|p|mul(mul(x,p),y))
    }).collect();
    let val:[[M;512];5]=std::array::from_fn(|j|std::array::from_fn(|p|block(g.h[j],p)));
    let mut seen:HashSet<(usize,[usize;5])>=HashSet::new();
    for row in data.chunks_exact(12){
        let f=|i:usize|u16::from_le_bytes([row[2*i],row[2*i+1]])as usize;
        let r=f(0);let q:[usize;5]=std::array::from_fn(|j|f(j+1));
        let len=b[r].all.len();
        for t in &ops{
            let p=q.map(|v|t[v]);assert!(q<=p);
            if !seen.insert((r,p)){continue}
            let m=(0..5).fold(g.lt[r],|x,j|x^val[j][p[j]]);
            for x in p{assert_eq!(mul(x,x),x)}
            b[r].push(Root{p,m});
            if p==q{b[r].reps.push(Root{p,m})}
        }
        assert!(b[r].all.len()>len)
    }
    b
}
fn exterior(z:&Geom,r:[usize;4],s:[Root;3])->Option<Vec<(usize,M)>>{
    let mut out=vec![];let mut double=false;
    for j in 0..5{
        let mut check=0;
        for a in 0..8{
            let mut p=273;
            for k in 0..3{p=mul(p,s[k].p[j]^((1-(a>>k&1))*273))}
            if p==0{continue}
            assert_eq!(mul(p,p),p);check^=p;
            match rank(p){1=>{},2 if !double=>{double=true},_=>return None}
            let x=(1..512).find(|&x|(0..5).all(|k|parity(z.h[k]&x)==(k==j))&&(0..3).all(|k|parity(z.f[r[k]]&x)==(a>>k&1!=0))).unwrap();
            out.push((x,block(z.h[j],p)))
        }
        assert_eq!(check,273)
    }
    Some(out)
}
#[derive(Default,Debug)]
struct Stats{
    stars:u64,empty:u64,initial:u64,matches:u64,commute:u64,
    thirds:u64,valid:u64,almost:u64,complete:u64,tests:u64,pairs:u64,full:u64,hit:u64,hash:u64,
}
#[inline(always)]
fn insert(e:&mut [u128;81],mut m:u128)->bool{
    while m!=0{
        let j=m.trailing_zeros() as usize;
        let x=e[j];
        if x==0{e[j]=m;return true}
        m^=x;
    }false
}
fn project(m:M,p:usize,q:usize)->M{
    // Clear the pivot of p in the B argument and q in the C argument.
    let i=p.trailing_zeros();let j=q.trailing_zeros();
    let mut y=m;
    for k in 0..9{
        if (m>>(i+9*k))&1!=0{y^=(p as M)<<(9*k)}
    }
    let x=((y>>(9*j))&511)as usize;
    y^atom(x,q)
}
fn check(a:usize,s:&[Term],i:usize)->bool{
    assert!(a>0&&a<512);
    let f=1<<a.trailing_zeros();let r=residual(s,f);
    let mut base=[0;81];
    for &[x,y,z]in s{
        assert!(x<512&&x!=0&&x!=a&&y>0&&y<512&&z>0&&z<512);
        assert!(insert(&mut base,atom(y,z)));
    }
    for k in 0..9{assert_eq!(residual(s,1<<k),if a&(1<<k)!=0{r}else{0})}
    let mut found=false;
    for (h,&[_,b,c]) in s.iter().enumerate(){
        let mut e=base;
        for k in 0..9{insert(&mut e,atom(b,1<<k));insert(&mut e,atom(1<<k,c));}
        let hit=!insert(&mut e,r);
        if i<200||hit{
            let mut n=[0;81];
            for &[_,u,v]in s{insert(&mut n,project(atom(u,v),b,c));}
            assert_eq!(hit,!insert(&mut n,project(r,b,c)));
        }
        if hit{println!("candidate {} {} point {} {:?}",i,h,a,s);found=true}
    }
    found
}

fn finish(z:&Geom,r:[usize;4],a:usize,roots:[Root;3],edge:[Pair;6],st:&mut Stats,file:&mut impl Write)->bool{
    st.valid+=1;
    // all six pairs correspond to distinct points in U/a
    let Some(ext)=exterior(z,r,roots)else{return false};
    st.almost+=1;
    // edge order 01,02,03,12,13,23. Coordinates on r0,r1,r2.
    let mut s=vec![];
    for (j,tag)in [3,5,1,6,2,4].into_iter().enumerate(){
        let i=(1..16).find(|&i|(0..3).all(|k|parity(i&r[k])==(tag>>k&1!=0))).unwrap();
        let (b,c)=edge[j];s.push([z.x[i],b,c]);
    }
    let mut split=None;
    for (x,v)in ext{
        if let Some((b,c))=rankone(v){s.push([x,b,c])}
        else{assert!(split.is_none()&&ranktwo(v));split=Some((x,v))}
    }
    let eval=|s:&[Term],st:&mut Stats,file:&mut dyn Write|{
        st.complete+=1;assert_eq!(s.len(),21);
        st.hash=st.hash.wrapping_mul(20639)^s.iter().fold(a as u64,|h,&[x,y,w]|h.rotate_left(7)^((x<<18|y<<9|w)as u64));
        st.tests+=21;
        for v in [z.x[a]].into_iter().chain(s.iter().flatten().copied()){file.write_all(&(v as u16).to_le_bytes()).unwrap()}
        if check(z.x[a],s,st.complete as usize){
            st.hit+=1;return true
        }
        let g=1<<z.x[a].trailing_zeros();
        let mut goal=residual(s,g);
        let list=s.iter().map(|t|atom(t[1],t[2])).collect::<Vec<_>>();
        let mut h=s.to_vec();
        for n in 0usize..1<<21{
            if n>0{goal^=list[n.trailing_zeros()as usize]}
            if !ranktwo(goal){continue}
            st.pairs+=1;
            let mask=n^(n>>1);
            for j in 0..21{h[j][0]=s[j][0]^(z.x[a]*(mask>>j&1))}
            for ((b,c),(d,e))in splits(goal){
                h.truncate(21);h.push([z.x[a],b,c]);h.push([z.x[a],d,e]);
                validate(&h);st.full+=1;
                if has_w(&h){println!("W {:?}",h);st.hit+=1;return true}
            }
        }
        false
    };
    if let Some((x,v))=split{
        assert_eq!(s.len(),19);
        for ((b,c),(d,e))in splits(v){
            s.truncate(19);s.push([x,b,c]);s.push([x,d,e]);if eval(&s,st,file){return true}
        }
    }else if eval(&s,st,file){return true}
    false
}
fn options(m:M)->[Pair;6]{
    let a=splits(m);std::array::from_fn(|i|if i%2==0{a[i/2].0}else{a[i/2].1})
}
fn star(z:&Geom,bank:&[Bank;16],a:usize,r:[usize;4],st:&mut Stats,log:&mut impl Write)->bool{
    st.stars+=1;
    if r.iter().any(|&k|bank[k].all.is_empty()){st.empty+=1;return false}
    let [b0,b1,b2,_]=r.map(|h|&bank[h]);
    assert!(b0.two.is_empty()&&b1.two.is_empty());
    for &x in &b0.reps{
        st.initial+=1;
        for q01 in rm(x.m){
            let Some(w)=b1.rem.get(&q01)else{continue};
            let edge=atom(q01.0,q01.1);
            let opts0=options(x.m^edge);
            for &i in w{
                st.matches+=1;
                let y=b1.all[i];if !x.ok(&y){continue}
                st.commute+=1;
                // At most one exterior group can have no separation yet.
                if (0..5).filter(|&g|[0,273].contains(&x.p[g])&&[0,273].contains(&y.p[g])).count()>1{continue}
                let opts1=options(y.m^edge);
                for h in 0..6{
                    let q02=opts0[h];let v=atom(q02.0,q02.1);
                    // Any rank-three root can be indexed by a removable simple.
                    // Rank-two roots are few enough to test directly.
                    for &l in b2.rem.get(&q02).into_iter().flatten().chain(b2.two.iter()){
                        let u=b2.all[l];
                        if !u.ok(&x)||!u.ok(&y)||!ranktwo(u.m^v){continue}
                        st.thirds+=1;
                        for j in 0..6{
                            let q12=opts1[j];let last=u.m^v^atom(q12.0,q12.1);
                            if let Some(q23)=rankone(last){
                                let q03=opts0[h^1];let q13=opts1[j^1];
                                if !ranktwo(atom(q03.0,q03.1)^atom(q13.0,q13.1)){continue}
                                let f=[q01,q02,q03,q12,q13,q23];
                                if finish(z,r,a,[x,y,u],f,st,log){return true}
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
    for arg in std::env::args().skip(1){
        let id:usize=arg.parse().unwrap();let z=geom(id);let b=load(id,&z);
        let mut file=std::fs::File::create(format!("tr{}.points",id)).unwrap();
        let mut log=std::fs::File::create(format!("tr{}.work",id)).unwrap();
        let mut st=Stats::default();
        for a in 1usize..16{
            for m in 1..16{
                if m>=m^a{continue}
                let mut r=(1..16).filter(|&i|!parity(a&i)&&parity(m&i)).collect::<Vec<_>>();
                assert_eq!(r.len(),4);
                r.sort_by_key(|&i|(!b[i].two.is_empty(),b[i].reps.len()));
                r[1..].sort_by_key(|&i|(!b[i].two.is_empty(),b[i].all.len()));
                r[2..].sort_by_key(|&i|b[i].all.len()+b[i].two.len()*100);
                let r:[usize;4]=r.try_into().unwrap();
                if star(&z,&b,a,r,&mut st,&mut file){println!("HIT {:?}",st);return}
                writeln!(log,"{} {} {} {} {} {} {:?}",a,m,r[0],r[1],r[2],r[3],st).unwrap()
            }
        }
        println!("{} {:?}",id,st)
    }
}
