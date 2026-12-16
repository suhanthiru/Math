// Affine rank-two searches shared by a batch of at most 64 spaces.
#[derive(Clone)]
struct FVariant{
    atoms:Vec<Pair>,
    cand:Vec<Pair>,
}
impl FVariant{
    fn build(atoms:Vec<Pair>)->Self{
        // All simple terms that may have been changed in reducing equal-B bases.
        let mut cand=vec![];
        let mut i=0;
        while i<atoms.len(){
            let mut j=i+1;while j<atoms.len()&&atoms[i].0==atoms[j].0{j+=1}
            let s=ordered(&atoms[i..j].iter().map(|t|t.1).collect::<Vec<_>>());
            cand.extend(s[1..].iter().map(|&v|(atoms[i].0,v)));i=j
        }
        Self{atoms,cand}
    }
}
fn family(f:&Full,g:&Component)->Vec<FVariant>{
    let p=points(g);
    for q in &p{
        let mut v=0;let mut h=q.m;
        while h!=0{let [a,b,_]=f[h.trailing_zeros()as usize];v^=av(a,b);h&=h-1}
        assert_eq!(v,av(q.a,q.b))
    }
    let mut vals=vec![];let dim=g.mask.count_ones()as usize;
    let mut target=[0;6];
    for j in 0..17{if g.mask>>j&1!=0{
        let [a,b,c]=f[j];for i in 0..6{if a>>i&1!=0{target[i]^=atom(b,c)}}
    }}
    choose(&p,dim,[0;18],&mut vec![],&mut |u|{
        let t=paired(f,u);
        let mut v=target;
        for (h,&(b,c))in u.iter().zip(&t){
            let mut a=h.a;
            while a!=0{v[a.trailing_zeros()as usize]^=atom(b,c);a&=a-1}
        }
        assert_eq!(v,[0;6]);
        vals.push(FVariant::build(t))
    });
    assert!(!vals.is_empty());vals
}
struct Input{
    t:usize,v:[usize;3],lt:[M;8],allowed:Vec<usize>,
}
impl Input{
    fn new(t:usize)->Self{
        let w=reduce(&(1..8).filter(|&a|!parity(a&t)).collect::<Vec<_>>());
        assert_eq!(w.len(),2);
        let v=[w[0],w[1],8];
        let point=|i:usize|(0..3).fold(0,|x,k|x^((i>>k&1)*v[k]));
        let allowed=(1..8).filter(|&r|(1..8).filter(|&i|!parity(i&r)&&rank(point(i))==1).count()>=2).collect::<Vec<_>>();
        assert_eq!(allowed.len(),[6,4][t&1]);
        let lt=std::array::from_fn(|i|target((0..16).find(|&f|(0..3).all(|k|parity(v[k]&f)==(i>>k&1!=0))).unwrap()));
        Self{t,v,lt,allowed}
    }
    fn center(&self,p:usize)->usize{(0..3).fold(0,|x,k|x^((p>>k&1)*self.v[k]))}
    fn audit(&self,f:&[M;17]){
        Segment{f:*f,v:self.v,lt:self.lt}.audit()
    }
}
#[derive(Default,Clone,Debug)]
struct Counts{
    spaces:u64,bases:u64,batches:u64,dimension:u64,
    calls:u64,raw:u64,two:u64,roots:u64,mixed:u64,balanced:u64,slots:u64,
    tests:u64,exterior:u64,possible:u64,strict:u64,hash:u64,
    maxdim:usize,
}
struct Batch{
    basis:Vec<M>,
    piv:[M;81],
    fs:Vec<[M;17]>,
    qs:Vec<(Pair,u64)>,
    width:usize,limit:usize,
}
impl Batch{
    fn new(width:usize,limit:usize)->Self{
        assert!(width>0&&width<=64&&limit>=17&&limit<=28);
        Self{basis:vec![],piv:[0;81],fs:vec![],qs:vec![],width,limit}
    }
    fn add(&mut self,z:&FVariant)->bool{
        if self.fs.len()==self.width{return false}
        let a:[M;17]=std::array::from_fn(|i|atom(z.atoms[i].0,z.atoms[i].1));
        let n=self.basis.len();let mut t=self.piv;
        for &x in &a{if put(&mut t,x){
            if self.basis.len()>=self.limit{self.basis.truncate(n);return false}
            self.basis.push(x)
        }}
        self.piv=t;
        let m=1u64<<self.fs.len();
        for &p in &z.cand{
            if let Some(x)=self.qs.iter_mut().find(|x|x.0==p){x.1|=m}
            else{self.qs.push((p,m))}
        }
        self.fs.push(a);true
    }
    fn clear(&mut self){self.piv.fill(0);self.basis.clear();self.fs.clear();self.qs.clear()}
}
struct Masks{v:[[u64;12];29],dim:usize,all:u64}
impl Masks{
    fn new(b:&Batch)->Self{
        // A bit in v[j][k] evaluates check k on coordinate j, in
        // parallel for all spaces in the batch. Each has dimension 17.
        let dim=b.basis.len()-17;
        let mut e=[0u128;81];
        for (j,&y)in b.basis.iter().enumerate(){
            let mut z=y|(1u128<<(81+j));
            while z&((1u128<<81)-1)!=0{
                let i=z.trailing_zeros()as usize;
                if e[i]==0{e[i]=z;break}
                z^=e[i]
            }
        }
        let mut v=[[0;12];29];
        for (i,f)in b.fs.iter().enumerate(){
            let mut p=[0u32;29];let mut free=(1u32<<b.basis.len())-1;
            for &q in f{
                let mut y=q;
                while y&((1u128<<81)-1)!=0{
                    let z=e[y.trailing_zeros()as usize];assert!(z!=0);y^=z
                }
                let mut z=(y>>81)as u32;
                while z!=0{
                    let j=z.trailing_zeros()as usize;
                    if p[j]==0{p[j]=z;free^=1<<j;break}
                    z^=p[j]
                }
            }
            assert_eq!(free.count_ones()as usize,dim);
            for k in 0..dim{
                let mut d=1u32<<free.trailing_zeros();free&=free-1;
                for j in (0..b.basis.len()).rev(){if (p[j]&d).count_ones()&1!=0{d|=1<<j}}
                while d!=0{v[d.trailing_zeros()as usize][k]|=1<<i;d&=d-1}
            }
        }
        Self{v,dim,all:u64::MAX>>(64-b.fs.len())}
    }
    #[inline]
    fn memberships(&self,mut z:u32)->u64{
        let mut w=[0u64;12];
        while z!=0{
            let h=&self.v[z.trailing_zeros()as usize];z&=z-1;
            for i in 0..self.dim{w[i]^=h[i]}
        }
        self.all&!w[..self.dim].iter().fold(0,|x,&y|x|y)
    }
}
struct Eq{
    p:[u64;36],ker:Vec<(M,u32)>,probe:[usize;4]
}
struct Kernel{
    rows:Vec<Eq>, maps:Masks, k:usize,
    tables:Vec<[M;256]>,
}
#[derive(Clone,Copy,Debug)]
struct Hit{x:M,ok:u64}
impl Kernel{
    fn parts(d:usize)->Vec<[usize;4]>{
        let mut ls=vec![];
        for i in 0..d{for j in i+1..d{
            let mut a=[0;4];let mut bits=vec![];
            for (k,p)in (0..d).filter(|&h|h!=i&&h!=j).enumerate(){
                a[k]=1<<p;
                if i>p{bits.push((k,1<<i))}
                if j>p{bits.push((k,1<<j))}
            }
            for m in 0usize..1<<bits.len(){
                let mut row=a;
                for (b,&(k,j))in bits.iter().enumerate(){if m>>b&1!=0{row[k]^=j}}
                ls.push(row)
            }
        }}
        assert_eq!(ls.len(),[35,155,651][d-4]);ls
    }
    fn new(b:&Batch,probe:&[[usize;4]],d:usize)->Self{
        let k=d-2;let bits=9*k;
        assert!(b.basis.len()+bits<=64&&d>=4&&d<=6);
        let mut p=[[0u64;29];64];
        for (i,&q)in b.basis.iter().enumerate(){
            for j in 0..d{
                let v=contract_c(q,PROBE[j])as u64;
                for l in 0..1<<j{p[l+(1<<j)][i]=p[l][i]^v}
            }
        }
        let mut tables=vec![];
        for z in b.basis.chunks(8){
            let mut a=[0;256];for(j,&q)in z.iter().enumerate(){for k in 0..1<<j{a[k+(1<<j)]=a[k]^q}}
            tables.push(a)
        }
        let mut rows=Vec::with_capacity(probe.len());
        for &probe in probe{
            let mut e=[0u64;36];let mut ker=vec![];
            for i in 0..b.basis.len(){
                let mut v=1u64<<(bits+i);
                for j in 0..k{v|=p[probe[j]][i]<<(9*j)}
                loop{
                    let h=v.trailing_zeros()as usize;
                    if h>=bits{
                        let z=(v>>bits)as u32;
                        ker.push((Kernel::ev(&tables,z),z));break
                    }
                    if e[h]==0{e[h]=v;break}
                    v^=e[h]
                }
            }
            rows.push(Eq{p:e,ker,probe})
        }
        Self{rows,maps:Masks::new(b),k,tables}
    }
    #[inline]
    fn ev(t:&[[M;256]],z:u32)->M{
        let mut x=0;for (i,l)in t.iter().enumerate(){x^=l[(z>>(8*i)&255)as usize]}x
    }
    fn scan(&self,y:M,out:&mut Vec<Hit>,mask:u64,c:&mut Counts){
        c.calls+=1;
        out.clear();let bits=9*self.k;let mut a=[0u64;64];
        for i in 0..self.k+2{
            let v=contract_c(y,PROBE[i])as u64;
            for j in 0..1<<i{a[j+(1<<i)]=a[j]^v}
        }
        'row:for e in &self.rows{
            let mut v=0;
            for j in 0..self.k{v|=a[e.probe[j]]<<(9*j)}
            while v&((1u64<<bits)-1)!=0{
                let r=e.p[v.trailing_zeros()as usize];if r==0{continue 'row}v^=r
            }
            let mut z=(v>>bits)as u32;
            let mut x=y^Self::ev(&self.tables,z);
            c.raw+=1u64<<e.ker.len();
            for j in 0usize..1<<e.ker.len(){
                if j!=0{let (u,w)=e.ker[j.trailing_zeros()as usize];x^=u;z^=w}
                if ranktwo(x){
                    c.two+=1;
                    let ok=self.maps.memberships(z)&mask;
                    if ok!=0{out.push(Hit{x,ok})}
                }
            }
        }
        out.sort_unstable_by_key(|h|h.x);
        out.dedup_by_key(|h|h.x)
    }
}
const PROBE:[usize;6]=[15,17,37,67,136,263];
