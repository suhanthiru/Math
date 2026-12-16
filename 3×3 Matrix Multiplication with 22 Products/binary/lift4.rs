//! Every possible length-23 lift of a length-19 decomposition of T/U.
//! U has dimension two. One point in U occurs twice by pigeonhole and
//! the published point rank bound. Try each such point and restore the
//! two missing slices by two rank-two affine-fiber tests.
mod space;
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
fn gray(ps:&[M],mut base:M)->Vec<(usize,M)>{
    let mut found=vec![];
    for n in 0..1usize<<ps.len(){
        if n>0{base^=ps[n.trailing_zeros() as usize]}
        if ranktwo(base){found.push((n^(n>>1),base))}
    }
    found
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
#[derive(Default,Debug)]
struct Counts{profiles:usize,first:usize,second_tests:usize,second:usize,lifts:usize,hits:usize}
fn run(line:&[usize],s:&[Term],cnt:&mut Counts){
    assert_eq!(s.len(),19);assert!(s.iter().all(|t|!line.contains(&t[0])));
    for x in 1..512{if line.iter().all(|v|!parity(x&v)){assert_eq!(residual(s,x),0)}}
    let ps:Vec<M>=s.iter().map(|&[_,b,c]|atom(b,c)).collect();
    cnt.profiles+=1;
    for i in 0..3{
        let a=line[i];let b=line[(i+1)%3];
        let f=bitdual(b,a);let g=bitdual(a,b);
        let mf=residual(s,f);let mg=residual(s,g);
        let mset=gray(&ps,mf);
        cnt.first+=mset.len();
        // Distinct first-slice splittings can request the same second test.
        let mut saved=std::collections::HashMap::new();
        for (x,m) in mset{
            for ((u,v),(w,z))in splits(m){
                for p in 0..2{for q in 0..2{
                    let want=mg^(p as M*atom(u,v))^(q as M*atom(w,z));
                    let answers=saved.entry(want).or_insert_with(||{
                        cnt.second_tests+=1;
                        gray(&ps,want)
                    });
                    cnt.second+=answers.len();
                    for &(y,n)in answers.iter(){
                        let mut t:Vec<Term>=s.iter().enumerate().map(|(j,&[r,u,v])|
                            [r^((x>>j&1)*b)^((y>>j&1)*a),u,v]).collect();
                        t.push([b^(p*a),u,v]);t.push([b^(q*a),w,z]);
                        for ((v1,w1),(v2,w2))in splits(n){
                            t.truncate(21);
                            t.push([a,v1,w1]);t.push([a,v2,w2]);
                            validate(&t);
                            cnt.lifts+=1;
                            if has_w(&t){
                                if cnt.hits==0{println!("W candidate {:?}",t)}
                                cnt.hits+=1;
                            }
                        }
                    }
                }}
            }
        }
    }
}
fn main(){
    let args:Vec<String>=std::env::args().skip(1).collect();
    let a:usize=args[0].parse().unwrap();let b:usize=args[1].parse().unwrap();
    assert!(a!=b&&a!=0&&b!=0);
    let mut cnt=Counts::default();
    let now=std::time::Instant::now();
    let input=std::fs::read_to_string(&args[2]).unwrap();
    let lines:Vec<_>=input.trim_start_matches('\u{feff}').lines().collect();
    let max=args.get(3).map(|x|x.parse().unwrap()).unwrap_or(lines.len());
    for l in lines.iter().take(max){
        let v:Vec<usize>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();
        assert_eq!(v.len(),57);
        let s:Vec<Term>=v.chunks_exact(3).map(|x|[x[0],x[1],x[2]]).collect();
        run(&[a,b,a^b],&s,&mut cnt);
        if cnt.profiles%30==0{println!("progress {:?} {:?}",cnt,now.elapsed())}
    }
    println!("final {:?} {:?}",cnt,now.elapsed())
}

