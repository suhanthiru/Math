// Exact calculation of v^T A v for a sparse vector of integer polynomials.
// Coefficients live in Z/(2^320). The caller proves that each final integer
// has magnitude <2^319, so it is recovered uniquely by signed reconstruction.
// Pass dimensions and lengths only from the companion Python verifier.
use std::slice;

#[repr(C)]
#[derive(Clone,Copy)]
pub struct Item {
    exp:u32,
    coeff:i32
}
type Coef=[u64;5];

#[inline(always)]
fn accumulate(value:&mut Coef,a:&Coef,k:i64){
    // k fits 63 bits, so each signed intermediate fits i128.
    let mut carry=0i128;
    for n in 0..5{
        let part=(a[n] as i128)*(k as i128)+(value[n] as i128)+carry;
        value[n]=part as u64;
        carry=part>>64;
    }
}

fn numbers()->[[usize;26];7]{
    let mut c=[[0usize;26];7];
    c[0]=[1;26];
    for r in 1..=6{
        for j in 1..26{c[r][j]=c[r-1][j-1]+c[r][j-1];}
    }
    c
}
#[inline(always)]
fn position(mut e:u32,c:&[[usize;26];7])->usize{
    let mut idx=0usize;let mut total=0usize;
    for r in 1..=6{
        total+=(e&31) as usize;
        idx+=c[r][total+r-1];
        e>>=5;
    }
    idx
}

#[no_mangle]
pub unsafe extern "C" fn expand_sos(
    n:usize,count:usize, ap:*const Coef, offp:*const usize,
    termp:*const Item, resultp:*mut Coef
)->i32{
    if n==0 || n>2000 || count==0 || count>1000000{return -1}
    let a=slice::from_raw_parts(ap,n*n);
    let off=slice::from_raw_parts(offp,n+1);
    let terms=slice::from_raw_parts(termp,count);
    let result=slice::from_raw_parts_mut(resultp,230230);
    result.fill([0;5]);
    if off[0]!=0 || off[n]!=count || off.windows(2).any(|t|t[0]>t[1]){return -2}
    for x in terms{
        if (x.exp>>30)!=0 || (0..6).map(|i| (x.exp>>(i*5)) & 31).sum::<u32>()>10 ||
             x.coeff.unsigned_abs() >= (1<<30) {return -3}
    }
    let c=numbers();
    for i in 0..n{
        let left=&terms[off[i]..off[i+1]];
        for j in 0..=i{
            let right=&terms[off[j]..off[j+1]];
            let b=&a[i*n+j];
            let factor=if i==j{1i64}else{2i64};
            for x in left{
                let u=(x.coeff as i64)*factor;
                for y in right{
                    let k=u*(y.coeff as i64);
                    let p=position(x.exp+y.exp,&c);
                    accumulate(&mut result[p],b,k);
                }
            }
        }
    }
    0
}
