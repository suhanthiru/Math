
use space::*;
type Term=[usize;3];
type Pair=(usize,usize);
type M=u128;
fn atom(b:usize,mut c:usize)->M{
    let mut v=0;
    while c!=0{
        let k=c.trailing_zeros();c&=c-1;v^=(b as M)<<(9*k);
    }
    v
}
fn target(f:usize)->M{
    let mut v=0;
    for i in 0..3{for j in 0..3{if f>>(3*i+j)&1!=0{
        for k in 0..3{v^=atom(1<<(3*j+k),1<<(3*k+i))}
    }}}
    v
}
fn residual(s:&[Term],f:usize)->M{
    let mut v=target(f);
    for &[a,b,c]in s{if parity(f&a){v^=atom(b,c)}}
    v
}
#[inline]
fn ranktwo(mut m:M)->bool{
    let mut b=0;
    while m!=0 && b==0 {b=m&511;m>>=9}
    let mut d=0;
    while m!=0{
        let t=m&511;m>>=9;
        if t==0||t==b{continue}
        if d==0{d=t;continue}
        if t!=d&&t!=(b^d){return false}
    }
    d!=0
}
fn splits(mut m:M)->[(Pair,Pair);3]{
    let orig=m;
    assert!(ranktwo(m));
    let (mut u,mut v,mut p,mut q)=(0,0,0,0);
    for j in 0..9{
        let x=(m&511)as usize;m>>=9;
        if x==0{continue}
        if u==0{u=x}
        if x!=u&&v==0{v=x}
        if x==u||x==u^v{p^=1<<j}
        if v!=0&&(x==v||x==u^v){q^=1<<j}
    }
    let ans=[((u,p),(v,q)),((u,p^q),(u^v,q)),((v,p^q),(u^v,p))];
    for &((b,c),(d,e))in &ans{assert_eq!(atom(b,c)^atom(d,e),orig)}
    ans
}
fn has_w(s:&[Term])->bool{
    // If two terms have the same first factor, write their paired matrix
    // as [b,d] I [c,e]^T. The third term must use a coordinate vector
    // u in that column space and v in that row space with u^T v=0.
    for h in 0..3{
        let mut prior=[usize::MAX;512];
        let k=(h+1)%3;let l=(h+2)%3;
        for (i,t) in s.iter().enumerate(){
            let j=prior[t[h]];prior[t[h]]=i;
            if j==usize::MAX{continue}
            let r=s[j];let (b,d,c,e)=(t[k],r[k],t[l],r[l]);
            assert!(b!=d&&c!=e);
            for v in s{
                if v[h]==t[h]{continue}
                if (v[k]==b && v[l]==e)||(v[k]==d&&v[l]==c)||(v[k]==b^d&&v[l]==c^e){return true}
            }
        }
    }
    false
}
fn validate(s:&[Term]){
    for j in 0..9{assert_eq!(residual(s,1<<j),0)}
    for h in 0..3{
        let mut counts=[0;512];
        for t in s{assert!(t[h]>0&&t[h]<512);counts[t[h]]+=1;assert!(counts[t[h]]<=2)}
    }
}
fn bitdual(a:usize,b:usize)->usize{
    (1..512).find(|&v|parity(a&v)&&!parity(b&v)).unwrap()
}

