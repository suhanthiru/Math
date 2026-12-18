fn block(mut h:usize,p:usize)->M{
    let mut z=0;
    while h!=0{
        let j=h.trailing_zeros()as usize;h&=h-1;
        for i in 0..3{
            z^=atom(((p>>(3*i))&7)<<(3*(j%3)),1<<(3*i+j/3))
        }
    }z
}
struct Geom{u:Vec<usize>,h:[usize;5],lt:[M;16],x:[usize;16],f:[usize;16]}
fn geom(id:usize)->Geom{
    let(_,r,d)=table()[id].clone();assert_eq!(r,15);
    let h:[usize;5]=span(&d).into_iter().filter(|&x|rank(x)==1).collect::<Vec<_>>().try_into().unwrap();
    assert_eq!(span(&h),span(&d));
    let u=reduce(&(1..512).filter(|&x|h.iter().all(|&v|!parity(x&v))).collect::<Vec<_>>());
    assert_eq!(u.len(),4);
    let dual=(0..4).map(|i|(1..512).find(|&p|(0..4).all(|j|parity(p&u[j])==(i==j))).unwrap()).collect::<Vec<_>>();
    let tag=|a:&[usize],i:usize|(0..4).fold(0,|s,j|s^((i>>j&1)*a[j]));
    let x=std::array::from_fn(|i|tag(&u,i));
    let f=std::array::from_fn(|i|tag(&dual,i));
    let lt=std::array::from_fn(|i|target(f[i]));
    for j in 0..16{assert_eq!(lt[j],block(f[j],273))}
    Geom{u,h,x,f,lt}
}
#[inline]
fn small(mut x:M)->usize{
    let mut piv=[0u16;9];let mut k=0;
    while x!=0{
        let mut b=x as u16&511;x>>=9;
        while b!=0{
            let h=b.trailing_zeros()as usize;
            if piv[h]==0{piv[h]=b;k+=1;if k==4{return 4}break}
            b^=piv[h]
        }
    }k
}

