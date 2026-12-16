//! Further necessary linear equations by contracting B,C to the
//! ordinary 3x3 matrix product. Sum <f,a_i> b_i c_i = f^T in F2.
#![allow(dead_code)]
use crate::complete::Set;
use crate::space::*;
pub struct Contract{
    pub key:Vec<u128>,
    pub goal:u128,
}
#[inline(always)]
fn col(mut x:u128,p:&mut [u128;128])->bool{
    while x!=0{
        let i=x.trailing_zeros()as usize;
        if p[i]==0{p[i]=x;return true}
        x^=p[i]
    }false
}
impl Contract{
    pub fn new(q:&Quotient)->Self{
        let b=reduce(&(0..512).filter(|&x|q.base.iter().all(|&a|!parity(a&x))).collect::<Vec<_>>());
        assert!(b.len()<=8);
        let key=q.points.iter().map(|&a|{
            b.iter().enumerate().map(|(j,&f)|(parity(f&a)as u128)<<(9*j)).sum()
        }).collect();
        let goal=b.iter().enumerate().map(|(j,&f)|(tr(f)as u128)<<(9*j)).sum();
        Contract{key,goal}
    }
    pub fn test(&self,f:&[usize],domains:&[Set])->bool{
        let mut piv=[0u128;128];
        let mut rhs=self.goal;
        for (&i,v)in f.iter().zip(domains){
            let w=self.key[i];
            let mut vals=v.all();let d=vals.next().unwrap();
            rhs^=w*(d as u128);
            let mut u=[0u16;16];let mut k=0;
            for x in vals{
                let mut m=x^d;
                while m!=0{
                    let j=m.trailing_zeros()as usize;
                    if u[j]==0{
                        u[j]=m;k+=1;
                        col(w*m as u128,&mut piv);
                        break
                    }
                    m^=u[j]
                }
                if k==9{break}
            }
        }
        !col(rhs,&mut piv)
    }
}
