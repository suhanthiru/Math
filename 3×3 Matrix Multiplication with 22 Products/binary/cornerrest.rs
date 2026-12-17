//! Restore the missing row at U = V + e10 after corner15.
#![allow(dead_code)]
mod space;
include!("fiber_core.rs");
use std::io::Write;
fn bd(b:usize,d:usize)->usize{(0..3).map(|j|(parity((b>>(3*j))&d)as usize)<<j).sum()}
fn ext(z:usize)->usize{(0..6).map(|j|((z>>j)&1)<<(j+j/2+1)).sum()}
fn form(d:usize)->usize{(d&1)|(d&2)<<2|(d&4)<<4}
fn proj(x:M,d:usize)->usize{(0..9).map(|j|bd((x>>(9*j))as usize,d)<<(3*j)).sum()}
fn low(mut x:M)->bool{
    if x==0{return false}
    let b=x>>(9*(x.trailing_zeros()/9))&511;
    while x!=0{let t=x&511;if t!=0&&t!=b{return false}x>>=9}
    true
}
fn rk(x:M)->usize{
    let mut p=[0;9];let mut r=0;
    for j in 0..9{
        let mut v=(x>>(9*j))as usize&511;
        while v!=0{
            let k=v.trailing_zeros()as usize;
            if p[k]==0{p[k]=v;r+=1;break}v^=p[k]
        }
    }r
}
fn coeff(e:&[(usize,M);27],x:M,d:usize)->Option<M>{
    let mut y=x;let mut v=proj(x,d);
    while v!=0{
        let (a,b)=e[v.trailing_zeros()as usize];if a==0{return None}
        v^=a;y^=b
    }
    assert_eq!(proj(y,d),0);Some(y)
}
fn spanm(k:&[M])->Vec<M>{
    let mut v=vec![0];for &x in k{for j in 0..v.len(){v.push(x^v[j])}}v
}
fn tensor(t:usize,b:usize)->bool{
    let r=(b>>(3*t.trailing_zeros()))&7;
    (0..3).all(|i|(b>>(3*i)&7)==(t>>i&1)*r)
}
#[derive(Default,Debug)]
struct Stats{
    rows:usize,shifts:usize,first:usize,lift:usize,points:usize,
    four:usize,seen:usize,missing:usize,doubles:usize,paired:usize,tests:usize,
    by:[usize;7],hash:u64,
}
fn miss(lt:&[M;8],k:&[M],d:M,q:M,st:&mut Stats)->bool{
    let mut rts:[Vec<M>;8]=std::array::from_fn(|_|vec![]);
    for j in 1..8{
        for &p in k{for u in [0,d]{
            let x=lt[j]^q^p^u;
            if ranktwo(x){rts[j].push(x);st.doubles+=1}
        }}
    }
    for r in 1..8{for t in r+1..8{
        let h=(1..8).find(|&j|j!=r&&j!=t&&j!=r^t).unwrap();
        for &x in &rts[r]{for &y in &rts[t]{
            st.paired+=1;
            for (x0,x1)in splits(x){for (y0,y1)in splits(y){
                for u in [x0,x1]{for v in [y0,y1]{
                    let m=lt[h]^atom(u.0,u.1)^atom(v.0,v.1);
                    for &p in k{for f in [0,d,q,d^q]{
                        st.tests+=1;
                        if low(m^p^f){
                            println!("HIT {:?} {} {} {} {} {} {} {} {:?} {:?} {:?} {:?} {} {}",lt,d,q,r,t,h,x,y,x0,x1,u,v,p,f);
                            return true
                        }
                    }}
                }}
            }}
        }}
    }}false
}
fn check(row:&[usize],z:usize,w:usize,idx:usize,st:&mut Stats,mut file:&mut impl Write)->bool{
    st.shifts+=1;
    let d=row[3];let rel=row[2]|1<<14;
    let mut s:[[usize;3];15]=std::array::from_fn(|j|if j==14{[row[0],row[1],0]}else{[row[4+j*3],row[5+j*3],row[6+j*3]]});
    let mut e=[(0,0);27];let mut k=vec![];
    for j in 0..15{
        if rel>>j&1!=0{s[j][2]^=form(d)|ext(z)}
        let mut y=atom(s[j][1],s[j][2]);let mut v=proj(y,d);
        while v!=0{
            let i=v.trailing_zeros()as usize;
            if e[i].0==0{e[i]=(v,y);break}
            v^=e[i].0;y^=e[i].1
        }
        if v==0{k.push(y)}
    }
    if coeff(&e,target(1),d).is_none(){return false}
    let Some(a)=coeff(&e,target(2),d)else{return false};
    let Some(b)=coeff(&e,target(4),d)else{return false};
    st.first+=1;
    let Some(c)=coeff(&e,target(w),d)else{return false};
    let k=spanm(&k);
    if k[1..].contains(&0){return false}
    assert!(k.len()<=64);
    st.lift+=1;st.by[k.len().ilog2()as usize]+=1;
    let rowf=[coeff(&e,target(1),d).unwrap(),a,b,c];
    let a=spanm(&rowf);
    // Every simple pair of a full rank-23 list is independent.
    if a[1..].iter().any(|v|k.contains(v)){return false}
    st.points+=1;
    let best:Vec<_>=a.iter().map(|&x|k.iter().map(|&y|rk(x^y)).min().unwrap()).collect();
    for p in 1..8{
        let fs=span(&[p]);let b:Vec<_>=(1..8).filter(|&j|!parity(j&p)).collect();
        let lab=[b[0],b[1],8];
        let tags:[usize;8]=std::array::from_fn(|j|(0..3).fold(0,|v,i|v^((j>>i&1)*lab[i])));
        for m in 1..8{
            if (1..8).all(|u|best[tags[u]]<=4-(parity(u&m)as usize)){
                st.four+=1;
                writeln!(&mut file,"{} {} {} {}",idx,z,p,m).unwrap();
            }
        }
    }
    for t in 1..8{
        let x=(1..8).find(|&j|j!=t).unwrap();
        let y=(1..8).find(|&j|j!=t&&j!=x&&j!=t^x).unwrap();
        let lt=std::array::from_fn(|i|a[(i&1)*x^(i>>1&1)*y^(i>>2&1)*8]);
        for &v in &k{
            let paired=a[t]^v;
            if !ranktwo(paired){continue}
            st.seen+=1;
            let ((b,c),(u,h))=splits(paired)[0];
            if !tensor(t,b)||!tensor(t,u){continue}
            st.hash=st.hash.wrapping_mul(1301153)^(idx as u64)^(z as u64)^(paired as u64);
            st.missing+=1;
            for q in [atom(b,h),atom(u,c),atom(b^u,c^h)]{
                if miss(&lt,&k,paired,q,st){println!("idx {} z {} t {} s {:?}",idx,z,t,s);return true}
            }
        }
    }
    false
}
fn main(){
    let args=std::env::args().skip(1).collect::<Vec<_>>();
    let a=std::fs::read(&args[0]).unwrap();let mut file=std::io::BufWriter::new(std::fs::File::create(&args[1]).unwrap());
    let w=args[2].parse().unwrap();
    assert_eq!(a.len()%92,0);
    let mut st=Stats::default();
    for (i,r)in a.chunks_exact(92).enumerate(){
        let row=r.chunks_exact(2).map(|v|u16::from_le_bytes([v[0],v[1]])as usize).collect::<Vec<_>>();
        st.rows+=1;
        let h=st.first;
        for z in 0..64{if check(&row,z,w,i,&mut st,&mut file){return}}
        assert!(st.first>h);
        if (i+1)%8192==0{println!("{} {:?}",i+1,st)}
    }
    file.flush().unwrap();println!("final {:?}",st)
}

