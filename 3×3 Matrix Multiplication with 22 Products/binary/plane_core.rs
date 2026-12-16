// Six occurrences in a three-space through a W center.
// Basis of L is v, the 17 exterior pairs are F, and lt[i] are
// representatives of T_L^* restricted to forms with values i on v.
#[derive(Clone)]
struct Segment{v:[usize;3], f:[M;17], lt:[M;8]}
impl Segment{
    fn point(&self,j:usize)->usize{
        (0..3).fold(0,|x,k|x^(((j>>k)&1)*self.v[k]))
    }
    fn line(&self,j:usize)->bool{
        (1..8).filter(|&i|!parity(i&j)&&rank(self.point(i))==1).count()>=2
    }
    fn audit(&self){
        let mut e=[0;81];
        assert!(self.v.iter().all(|&u|u>0&&u<512));
        assert_eq!(span(&self.v).len(),8);
        for &x in &self.f{assert!(put(&mut e,x))}
        for j in [1,2,4]{assert!(put(&mut e,self.lt[j]))}
        for i in 0..9{
            let t=self.v.iter().enumerate().fold(0,|k,(h,&x)|k|(((x>>i)&1)<<h));
            let mut e=[0;81];for &m in &self.f{put(&mut e,m);}
            assert!(!put(&mut e,target(1<<i)^self.lt[t]))
        }
    }
}
#[inline]
fn reduce_pair(e:&[u128;81],mut v:M)->M{
    while v!=0{
        let p=e[v.trailing_zeros()as usize];
        if p==0{break}
        v^=p
    }v
}
fn put(e:&mut[u128;81],v:M)->bool{
    let x=reduce_pair(e,v);
    if x==0{return false}
    e[x.trailing_zeros()as usize]=x;true
}
#[inline]
fn contract_c(m:M,mut c:usize)->usize{
    let mut v=0u128;
    while c!=0{v^=m>>(9*c.trailing_zeros());c&=c-1}
    (v&511)as usize
}
fn ev(m:M)->[usize;16]{
    let mut a=[0;16];
    for (i,c)in [345,191,234,19].into_iter().enumerate(){
        let x=contract_c(m,c);
        for j in 0..1<<i{a[j+(1<<i)]=a[j]^x}
    }a
}
struct ProbeRow{a:usize,b:usize,e:[u64;18],k:Vec<M>}
struct PlaneProbe{rows:Vec<ProbeRow>}
fn expand(f:&[M;17],mut m:u64)->M{
    let mut q=0;
    while m!=0{q^=f[m.trailing_zeros()as usize];m&=m-1}
    q
}
impl PlaneProbe{
    fn new(f:&[M;17])->Self{
        let v=f.map(ev);let mut rows=Vec::with_capacity(35);
        assert_eq!(span(&[345,191,234,19]).len(),16);
        for a in 1..16{for b in a+1..16{
            if b>=a^b{continue}
            let mut e=[0u64;18];let mut k=vec![];
            for i in 0..17{
                let mut z=(v[i][a]as u64)|((v[i][b]as u64)<<9)|(1<<(18+i));
                loop{
                    let j=z.trailing_zeros()as usize;
                    if j>=18{k.push(expand(f,z>>18));break}
                    if e[j]==0{e[j]=z;break}z^=e[j]
                }
            }
            rows.push(ProbeRow{a,b,e,k})
        }}
        assert_eq!(rows.len(),35);PlaneProbe{rows}
    }
    fn fiber(&self,s:&Segment,x:M,st:&mut Report,check:bool)->Vec<M>{
        let v=ev(x);let mut out=vec![];st.calls+=1;
        'row:for w in &self.rows{
            let mut z=(v[w.a]|(v[w.b]<<9))as u64;
            while z&262143!=0{
                let p=w.e[z.trailing_zeros()as usize];
                if p==0{continue 'row}
                z^=p
            }
            let mut r=x^expand(&s.f,z>>18);
            st.tries+=1u64<<w.k.len();
            for j in 0usize..1<<w.k.len(){
                if j!=0{r^=w.k[j.trailing_zeros()as usize]}
                if ranktwo(r){out.push(r)}
            }
        }
        out.sort_unstable();out.dedup();st.out+=out.len()as u64;
        if check{
            let mut more=vec![];let mut r=x;
            for j in 0usize..1<<17{
                if j!=0{r^=s.f[j.trailing_zeros()as usize]}
                if ranktwo(r){more.push(r)}
            }
            more.sort_unstable();assert_eq!(out,more);st.checks+=1
        }
        out
    }
}
fn cuts(x:M)->[Pair;6]{
    let p=splits(x);
    std::array::from_fn(|i|if i%2==0{p[i/2].0}else{p[i/2].1})
}
#[derive(Debug,Default)]
struct Report{
    seed:u64,calls:u64,tries:u64,out:u64,nonempty:u64,
    checks:u64,balanced:u64,mixed:u64,tests:u64,hash:u64,
}
fn lift_pair(s:&Segment,r:usize,t:usize,singles:&[Pair],repeat:&[Pair],st:&mut Report)->bool{
    let p=(1..8).find(|&p|!parity(p&r)&&!parity(p&t)).unwrap();
    let z=(1..8).find(|&h|parity(h&p)).unwrap();
    let mut e=[0;81];
    for &m in &s.f{put(&mut e,m);}
    assert!(put(&mut e,s.lt[r]));assert!(put(&mut e,s.lt[t]));
    let goal=reduce_pair(&e,s.lt[z]);assert_ne!(goal,0);
    for (u,w)in [(singles,repeat),(repeat,singles)]{
        for &(b,c)in u{
            let mut f=e;
            for i in 0..9{put(&mut f,atom(1<<i,c));put(&mut f,atom(b,1<<i));}
            let h=reduce_pair(&f,goal);
            for &(g,k)in w{
                st.tests+=1;
                // Either an opposite simple or no opposite simple can be used.
                if h==0||reduce_pair(&f,h^atom(g,k))==0{
                    println!("HIT segment {} p {} q {} {} opposite {} {} tags {} {} singles {:?} repeat {:?} L {:?} F {:?}",
                       st.seed,s.point(p),b,c,g,k,r,t,singles,repeat,s.v,s.f);
                    return true
                }
            }
        }
    }
    false
}
fn lifter(s:&Segment,st:&mut Report,check:bool)->bool{
    st.seed+=1;
    if check||st.seed<=32{s.audit()}
    let prob=PlaneProbe::new(&s.f);
    let mut seen=false;
    let allowed=(1..8).filter(|&i|s.line(i)).collect::<Vec<_>>();
    // r is the form vanishing on the line with both doubled factors.
    for &r in &allowed{
        let ls=prob.fiber(s,s.lt[r],st,check);
        if ls.is_empty(){continue}
        if !seen{st.nonempty+=1;seen=true}
        for &t in &allowed{
            if t<=r{continue}
            let ds=prob.fiber(s,s.lt[t],st,check);
            for &x in &ls{for &y in &ds{
                st.balanced+=1;
                if lift_pair(s,r,t,&cuts(x),&cuts(y),st){return true}
            }}
        }
        for &x in &ls{
            st.hash=st.hash.wrapping_mul(0x18d671ca31)^(x as u64)^((x>>64)as u64);
            // r selects the two singleton positions. Choose which singleton
            // is seen by t. Replacing t by t+r exchanges them.
            for t in 1..8{
                if t>=t^r{continue}
                for (i,j) in splits(x){
                    for (a,b) in [(i,j),(j,i)]{
                        let ds=prob.fiber(s,s.lt[t]^atom(a.0,a.1),st,check);
                        for y in ds{
                            st.mixed+=1;
                            if lift_pair(s,r,t,&[a,b],&cuts(y),st){return true}
                        }
                    }
                }
            }
        }
    }
    false
}
