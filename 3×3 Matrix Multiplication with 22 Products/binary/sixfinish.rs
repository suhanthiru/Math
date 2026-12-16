//! Six products in a physical row of T_p with p modulo that row of matrix rank 1.
//! Unrestricted over F2 within this case. The top row of p is one of 0,2,4,6.
//! Column zero of C is either zero or d on the 15 exterior products.
//! The table has 1,298,515 unordered certificates, 14 terms apiece.
use std::io::{BufRead,BufReader};
use std::collections::BTreeMap;
#[inline(always)]
fn col(c:u16,i:u32)->usize{
    let x=(c>>i)as usize;(x&1)|((x&8)>>2)|((x&64)>>4)
}
#[inline(always)]
fn bd(b:u16,d:usize)->usize{
    let u=(b as usize)&(73*d);let v=u^(u>>1)^(u>>2); (v&1)|((v&8)>>2)|((v&64)>>4)
}
fn e0(d:usize)->u16{((d&1)|((d&2)<<2)|((d&4)<<4))as u16}
fn unpack(w:usize)->u16{(e0(w&7)<<1)|(e0(w>>3)<<2)}
fn simple(x:u64)->Option<(u16,u16)>{
    assert!(x!=0);
    let mut y=x;
    while y&511==0{y>>=9}
    let v=y&511;y>>=9;
    while y!=0{let t=y&511;if t!=0&&t!=v{return None}y>>=9}
    let mut p=0;
    for i in 0..5{if (x>>(9*i))&511!=0{p|=1<<(4+i)}}
    Some((p,v as u16))
}
#[inline(always)]
fn prod(x:usize,y:usize)->u32{
    (((x&1)|((x&2)<<6)|((x&4)<<12))*y)as u32
}
#[derive(Default)]
struct Linear{p:[u64;21],depend:[u16;15],dim:usize}
impl Linear{
    #[inline(always)]
    fn red(&self,mut v:u64)->u64{
        let mut add=0;
        while (v as u32)!=0{
            let j=v.trailing_zeros()as usize;
            if self.p[j]!=0{v^=self.p[j]}
            else{add|=1<<j;v&=v-1}
        }
        add|v
    }
    #[inline]
    fn add(&mut self,v:u32,i:usize){
        let mut z=v as u64|(1<<(32+i));
        while (z as u32)!=0{
            let j=z.trailing_zeros()as usize;
            let a=self.p[j];
            if a==0{self.p[j]=z;return}
            z^=a
        }
        self.depend[self.dim]=(z>>32)as u16;self.dim+=1
    }
}
#[derive(Clone,Copy,Default)]
struct List{
    a:[u16;15],b:[u16;15],c:[u16;15],packed:[usize;15]
}
#[derive(Debug,Default)]
struct Counts{
    many:u64,schemes:[u64;2],hits:usize,hash:u64,
    lists:u64,simples:u64,strong:u64,pd:u64,choices:u64,rows:u128,
    hist:BTreeMap<(u32,u32,usize,usize),u64>,
}
fn run(s:&List,mask:u16,h:&mut Counts){
    let mut pts=[0u16;15];
    let mut n=0;let mut m=mask;
    while m!=0{
        let i=m.trailing_zeros() as usize;m&=m-1;
        if n==0||s.a[i]!=pts[n-1]{pts[n]=s.a[i];n+=1}
    }
    if mask.count_ones()<4{return}
    h.strong+=1;
    for d in 1..8{
        let mut images=0u32;let mut vecs=[0usize;15];
        for j in 0..15{
            vecs[j]=bd(s.b[j],d);
            if mask>>j&1!=0{images|=1<<vecs[j]}
        }
        if images&!1u32==0{continue}
        let mut live=images&!1u32;
        let a=live.trailing_zeros();live&=live-1;
        if live==0{continue}
        let b=live.trailing_zeros();live&=live-1;
        if live&!(1<<(a^b))==0{continue}
        h.pd+=1;
        let mut el=Linear::default();
        for j in 0..15{el.add(prod(vecs[j],(s.packed[j]<<1)|((mask>>j)as usize&1)),j)}
        let corr=el.red((d*2)as u64);
        let mut terms=[[0u64;3];7];
        for j in 0..3{for i in 0..7{terms[i][j]=el.red(1u64<<(7*j+i))}}
        let mut z=terms[0];
        for k in 0..64{
            if k!=0{
                let i=(k as u32).trailing_zeros()as usize+1;
                for j in 0..3{z[j]^=terms[i][j]}
            }
            if z[0]as u32!=0{continue}
            if (z[1]as u32!=0&&z[1]as u32!=corr as u32)||(z[2]as u32!=0&&z[2]as u32!=corr as u32){continue}
            for p in [0usize,2,4,6]{
                let y=z[1]^(if p&2!=0{corr}else{0});
                let t=z[2]^(if p&4!=0{corr}else{0});
                if (y|t) as u32!=0{continue}
                restore(s,mask,d,p,(k^(k>>1))as usize,[(z[0]>>32)as u16,(y>>32)as u16,(t>>32)as u16],&el,h);
                h.choices+=1;h.rows+=1u128<<(3*el.dim);
                *h.hist.entry((mask.count_ones(),n as u32,el.dim,if p==0{1}else{2})).or_default()+=1;
            }
        }
    }
}
fn search(mut s:List,h:&mut Counts){
    h.lists+=1;
    let mut v=[0u64;14];
    for i in 0..14{
        assert!(s.a[i]!=0&&s.a[i]<512&&s.a[i]&15==0&&s.b[i]>0&&s.b[i]<512&&s.c[i]>0&&s.c[i]<512&&s.c[i]&73==0);
        s.packed[i]=col(s.c[i],1)|(col(s.c[i],2)<<3);
        assert_eq!(unpack(s.packed[i]),s.c[i]);
        for j in 0..5{if s.a[i]>>(4+j)&1!=0{v[i]|=(s.b[i]as u64)<<(9*j)}}
    }
    let mut x=0;
    for t in 1u16..16384{
        x^=v[t.trailing_zeros()as usize];
        if let Some((a,b))=simple(x){
            let m=t^(t>>1);if m.count_ones()<3{continue}
            h.simples+=1;
            s.a[14]=a;s.b[14]=b;
            run(&s,m|16384,h);
        }
    }
}
fn main(){
    let a:Vec<String>=std::env::args().skip(1).collect();
    let skip=a[0].parse::<usize>().unwrap();let n=a[1].parse::<usize>().unwrap();
    let mut h=Counts::default();
    let start=std::time::Instant::now();
    use std::io::Write;
    let mut log=a.get(2).map(|s|std::fs::File::create(s).unwrap());
    let reader=BufReader::new(std::fs::File::open("projected248.txt").unwrap());
    for l in reader.lines().skip(skip).take(n){
        let l=l.unwrap();let v:Vec<u16>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();assert_eq!(v.len(),42);
        let mut s=List::default();for i in 0..14{s.a[i]=v[3*i];s.b[i]=v[3*i+1];s.c[i]=v[3*i+2]}
        search(s,&mut h);
        if h.hits!=0{panic!("tangent hit needs an arithmetic lift test")}
        if h.lists%20000==0{
            if let Some(f)=log.as_mut(){writeln!(f,"{} {} {} {} {} {} {} {} {} {:016x}",h.lists,h.simples,h.pd,h.choices,h.rows,h.many,h.schemes[0],h.schemes[1],h.hits,h.hash).unwrap()}
        }
    }
    println!("{:?} {:.3}s",h,start.elapsed().as_secs_f64());
}
// Finish the six-term interior tensor by enumerating bases of its image.
mod space;
include!("fiber_core.rs");
fn extend_basis(e:&mut[u128;81],mut v:u128)->bool{
    while v!=0{
        let j=v.trailing_zeros()as usize;
        if e[j]==0{e[j]=v;return true}
        v^=e[j]
    }
    false
}
fn test(l:&[Term;21],p:usize,h:&mut Counts){
    let mut base=[0;81];let mut val=target(8);
    for &[a,b,c]in l{
        assert!(a>0&&a&8==0&&b>0&&c>0);
        let q=atom(b,c);
        assert!(extend_basis(&mut base,q));
        let z=((a as u64)<<18)|((b as u64)<<9)|(c as u64);
        h.hash=h.hash.wrapping_mul(0xa037abb5)^z
    }
    for i in [1,2,4,16,32,64,128,256]{
        assert_eq!(residual(l,i),if i&p!=0{val}else{0})
    }
    let tag=(p!=8)as usize;
    h.schemes[tag]+=1;
    if h.schemes[tag]==1{println!("example {} {:?}",p,l)}
    for (idx,&[_,b,c]) in l.iter().enumerate(){
        let mut sol=base;
        for i in 0..9{
            extend_basis(&mut sol,atom(b,1<<i));
            extend_basis(&mut sol,atom(1<<i,c));
        }
        if !extend_basis(&mut sol,val){
            h.hits+=1;
            println!("HIT {} {} {:?}",p,idx,l);
            let path=format!("hit248-{}-{}.bin",std::process::id(),h.hits);
            let mut rec=vec![p as u8,0];
            for &t in l{for v in t{rec.extend((v as u16).to_le_bytes())}}
            std::fs::write(path,&rec).unwrap();
        }
    }
}
#[derive(Copy,Clone,Default)]
struct Choice{mask:u8,a:usize,c:usize}
struct Grid{
    d:usize,unit:[usize;3],small:[u8;21],right:[usize;21],left:[usize;21],
}
impl Grid{
    fn new(d:usize)->Grid{
        let pivot=d&d.wrapping_neg();
        let mut x=7^pivot;let u=x&x.wrapping_neg();x^=u;
        let map=|w|w^(if w&d!=0{pivot}else{0});
        let sm=std::array::from_fn(|i|{let a=i/3+1;let w=i%3+1;
            (0..3).map(|j|(((a>>j)&1)*w)<<(2*j)).sum::<usize>()as u8});
        Grid{d,unit:[map(u),map(x),pivot],
             small:sm,right:std::array::from_fn(|j|[u,x,u^x][j%3]),
             left:std::array::from_fn(|j|j/3+1)}
    }
    fn complete(&self,l:&mut[Term;21],p:usize,e:[u16;6],ch:&[Choice;6],h:&mut Counts){
        let mut b=[0usize;6];
        for k in 0..6{
            let mut r=1u16<<k;
            while r&63!=0{r^=e[(r&63).trailing_zeros()as usize]}
            r>>=6;
            while r!=0{
                let j=r.trailing_zeros()as usize;r&=r-1;
                b[j]^=self.unit[k%2]<<(3*(k/2))
            }
        }
        for j in 0..6{
            assert!(bd(b[j]as u16,self.d)==0);
            l[15+j]=[ch[j].a,b[j],ch[j].c]
        }
        test(l,p,h)
    }
    fn fill(&self,l:&mut[Term;21],p:usize,e:[u16;6],ch:&mut[Choice;6],v:&[Choice],k:usize,h:&mut Counts){
        if k==6{return self.complete(l,p,e,ch,h)}
        if v.len()+k<6{return}
        for i in 0..=v.len()+k-6{
            let mut r=v[i].mask as u16|(1<<(6+k));
            while r&63!=0{
                let j=(r&63).trailing_zeros()as usize;
                if e[j]!=0{r^=e[j];continue}
                let mut a=e;a[j]=r;ch[k]=v[i];
                self.fill(l,p,a,ch,&v[i+1..],k+1,h);break
            }
        }
    }
}
fn restore(s:&List,mask:u16,d:usize,p0:usize,w:usize,x0:[u16;3],el:&Linear,h:&mut Counts){
    let p=8+p0;
    let g=Grid::new(d);
    let y=unpack(w)^e0(d);
    let mut l=[[0;3];21];
    let mut eval=[[0u16;21];15];
    for i in 0..15{
        l[i]=[s.a[i]as usize,s.b[i]as usize,(s.c[i]^((mask>>i&1)*y))as usize];
        for k in 0..21{
            if (bd(s.b[i],g.right[k])&g.left[k]).count_ones()%2!=0{
                eval[i][k]=l[i][2]as u16
            }
        }
    }
    let n=1usize<<el.dim;
    let mut vars=vec![0u16;n];
    for j in 1..n{vars[j]=vars[j&(j-1)]^el.depend[j.trailing_zeros()as usize]}
    let values:[Vec<[u16;21]>;3]=std::array::from_fn(|j|{
        let mut target=[0u16;21];
        for k in 0..21{
            let a=g.left[k];let t=e0(g.right[k]);
            target[k]=((a>>j&1)as u16)*t^(((p0>>j&1)&a)as u16)*(t<<1)
        }
        vars.iter().map(|&z|{
            let mut v=target;let mut x=z^x0[j];
            while x!=0{let i=x.trailing_zeros()as usize;x&=x-1;
                for k in 0..21{v[k]^=eval[i][k]}
            }
            v
        }).collect()
    });
    let mut ways=vec![[0u32;3];n*n];
    for i in 0..3{
        let j=(i+1)%3;
        for u in 0..n{for v in 0..n{
            let mut ok=0u32;
            for k in 0..21{
                let a=g.left[k];let x=values[i][u][k];let y=values[j][v][k];
                if a>>i&1==0&&x!=0{continue}
                if a>>i&1!=0&&a>>j&1!=0&&x!=y{continue}
                ok|=1<<k
            }
            ways[n*u+v][i]=ok
        }}
    }
    for u in 0..n{for v in 0..n{
        let ok=ways[n*u+v][0];if ok.count_ones()<6{continue}
        for z in 0..n{
            let mut r=ok&ways[n*v+z][1]&ways[n*z+u][2];
            if r.count_ones()<6{continue}
            h.many+=1;
            let row=[vars[u]^x0[0],vars[v]^x0[1],vars[z]^x0[2]];
            for i in 0..15{
                l[i][0]=(s.a[i]as usize)|((row[0]>>i&1) as usize)|((row[1]>>i&1) as usize)<<1|((row[2]>>i&1) as usize)<<2
            }
            let mut list=[Choice::default();21];let mut tot=0;
            while r!=0{
                let k=r.trailing_zeros()as usize;r&=r-1;
                let c=values[0][u][k]|values[1][v][k]|values[2][z][k];
                assert!(c!=0);
                list[tot]=Choice{mask:g.small[k],a:g.left[k],c:c as usize};tot+=1
            }
            g.fill(&mut l,p,[0;6],&mut [Choice::default();6],&list[..tot],0,h)
        }
    }}
}

