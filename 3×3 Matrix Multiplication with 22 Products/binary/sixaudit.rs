//! Independent linear check for the class-248 six-row obstruction.
//! Use the kernel after deleting x in the first mode to list all extra
//! simple pairs, then one 63-by-51 linear system for all three rows.
//! Input triples use trace order. No geometry table is loaded here.
use std::io::{BufRead,BufReader};
type Term=[u16;3];
#[inline(always)]
fn bp(x:u16,y:u16)->u64{
    let mut r=0;for i in 0..5{if x>>i&1!=0{r|=(y as u64)<<(9*i)}}r
}
fn verify(s:&[Term;14]){
    let mut v=[0u16;81];let mut rows=[0u64;45];
    for &[x,y,z]in s{
        assert!(x<512&&x&15==0&&x!=0&&y>0&&y<512&&z>0&&z<512&&z&73==0);
        for j in 0..9{if (y>>j)&1!=0{for k in 0..9{if (z>>k)&1!=0{v[9*j+k]^=x}}}}
        let mut p=bp(x>>4,y);
        while p!=0{
            let i=p.ilog2()as usize;
            if rows[i]==0{rows[i]=p;break}
            p^=rows[i]
        }
        assert_ne!(p,0)
    }
    for j in 0..9{for k in 0..9{
        let t=if j%3==k/3{(1u16<<(3*(k%3)+j/3))&!15}else{0};
        assert_eq!(t,v[j*9+k])
    }}
}
#[inline]
fn add(e:&mut[u64;64],mut x:u64)->bool{
    while x!=0{
        let j=x.ilog2()as usize;
        if e[j]==0{e[j]=x;return true}
        x^=e[j]
    }
    false
}
#[inline]
fn dot(b:u16,d:u16)->u64{
    (0..3).fold(0,|z,j|z|(((((b>>(3*j))&d).count_ones()&1)as u64)<<j))
}
#[derive(Debug,Default)]
struct Audit{
    lists:u64,extras:u64,admissible:u64,classes:[u64;4],rows:[u128;4]
}
fn extras(s:&[Term;14],x:u16,b:u16,support:u16,stat:&mut Audit){
    assert!(b!=0&&x!=0);
    if support.count_ones()<3{return}
    stat.extras+=1;
    // Coordinates are three copies of F2^3 x (F2 + F2^6).
    // Place the three B coordinates into each successive 3-bit block,
    // independently of the 7-bit row layout in sixfinish.rs.
    for d in 1..8{
        let mut span=1u64;
        let mut cols=[0u64;15];
        for j in 0..15{
            let (b,c)=if j<14{(s[j][1],s[j][2])}else{(b,0)};
            let a=dot(b,d);
            if j==14||support>>j&1!=0{
                let mut h=span;
                while h!=0{span|=1<<(h.trailing_zeros()as u64^a);h&=h-1}
                cols[j]=a
            }
            for (k,r) in [1,2,4,5,7,8].iter().enumerate(){
                if c>>r&1!=0{cols[j]|=a<<(3*(k+1))}
            }
        }
        if span!=255{continue}
        stat.admissible+=1;
        let mut e=[0u64;64];let mut rank=0;
        for i in 0..3{for &c in &cols{rank+=add(&mut e,c<<(21*i)) as u32}}
        let base=(1u64<<44)|(1<<22)|1;
        for k in 1..=6{rank+=add(&mut e,base<<(3*k))as u32}
        let sh=(0..3).fold(0u64,|m,h|m|(((d>>h)&1)as u64)<<(3+6*h));
        for j in 0..4{
            let mut v=base^((j&1)as u64*sh<<21)^((j>>1)as u64*sh<<42);
            while v!=0{
                let i=v.ilog2()as usize;
                if e[i]==0{break}
                v^=e[i]
            }
            if v==0{stat.classes[j]+=1;stat.rows[j]+=1u128<<(51-rank)}
        }
    }
}
fn audit(s:&[Term;14],stat:&mut Audit){
    verify(s);stat.lists+=1;
    for x in 1u16..32{
        let mut pivot=[0u64;45];
        let mut b=[0u16;15];let mut combos=[0u16;15];let mut n=0;
        for (j,&[a,y,_]) in s.iter().enumerate(){
            let u=a>>4;
            let flag=u>>x.ilog2()&1;
            let q=u^(flag*x);
            let mut z=bp(q,y)|(1u64<<(45+j));
            while z&((1u64<<45)-1)!=0{
                let p=z.trailing_zeros()as usize;
                if pivot[p]==0{pivot[p]=z;break}
                z^=pivot[p]
            }
            if z&((1u64<<45)-1)==0{
                let mut m=(z>>45)as u16;
                combos[n]=m;
                while m!=0{
                    let k=m.trailing_zeros()as usize;m&=m-1;
                    if s[k][0]>>(4+x.ilog2())&1!=0{b[n]^=s[k][1]}
                }
                n+=1
            }
        }
        for m in 1..1usize<<n{
            let mut r=m;let mut y=0;let mut h=0;
            while r!=0{let k=r.trailing_zeros()as usize;r&=r-1;y^=b[k];h^=combos[k]}
            extras(s,x,y,h,stat)
        }
    }
}
fn main(){
    let args:Vec<_>=std::env::args().skip(1).map(|v|v.parse::<usize>().unwrap()).collect();
    let mut stats=Audit::default();
    let f=std::fs::File::open("projected248.txt").unwrap();
    for l in BufReader::new(f).lines().skip(args[0]).take(args[1]){
        let v=l.unwrap();let mut t=v.split_whitespace();
        let s=std::array::from_fn(|_|std::array::from_fn(|_|t.next().unwrap().parse::<u16>().unwrap()));
        assert!(t.next().is_none());audit(&s,&mut stats)
    }
    println!("{:?}",stats);
    if args[0]==0&&args[1]==1298515{
        assert_eq!(stats.lists,1298515);assert_eq!(stats.extras,1734753);
        assert_eq!(stats.admissible,129121);assert_eq!(stats.rows,[355097936,0,0,0]);
    }
}
