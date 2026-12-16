// Standalone incidence audit, fully independent of the recorded overlap table.
// A signed star X(x) uses the less frequent colour for graph edges.
use std::collections::BTreeSet;
type U=u32;
const ALL:U=(1<<21)-1;
type Star=[U;21];

fn read_stars()->Vec<Star>{
    let file=std::fs::read_to_string("discovery18.txt").unwrap();
    let mut stars=vec![];
    let mut counts=[0;3];
    for line in file.lines(){
        let mut it=line.split_whitespace();
        assert_eq!(it.next(),Some("21"));
        let r:Star=std::array::from_fn(|_|it.next().unwrap().parse().unwrap());
        assert!(it.next().is_none());
        for i in 0..21{
            assert!(r[i]&(!ALL|1<<i)==0);
            assert!((10..=11).contains(&r[i].count_ones()));
            for j in 0..i{assert_eq!((r[i]>>j)&1,(r[j]>>i)&1)}
        }
        let l=excess(&r);
        assert!(matches!(l,0|2|4));
        counts[(l/2) as usize]+=1;
        stars.push(r)
    }
    assert_eq!(counts,[6,15,3]);
    stars
}
fn excess(a:&Star)->i64{
    a.iter().map(|r|r.count_ones() as i64-10).sum()
}
fn take(x:&mut U)->usize{
    let i=x.trailing_zeros() as usize;
    *x &= *x-1;i
}
// Directly extend partial injections from the non-neighbours of v in g
// into h. At each step the images of both edges and nonedges are forced.
fn embed(g:&Star,h:&Star,left:U,used:U,choices:&Star,first_only:bool,dst:&mut BTreeSet<U>)->bool{
    if left==0{dst.insert(used);return true}
    let mut t=left;let mut best=22;let mut from=0;
    while t!=0{
        let i=take(&mut t);
        let n=choices[i].count_ones();
        if n==0{return false}
        if n<best{best=n;from=i}
    }
    let rest=left^(1<<from);
    let mut to=choices[from];let mut valid=false;
    while to!=0{
        let i=take(&mut to);let mut current=*choices;let mut a=rest;
        while a!=0{
            let k=take(&mut a);
            // A pair in opposite-colour neighbourhoods changes edge status.
            if g[from]>>k&1==0{current[k]&=h[i]}
            else{current[k]&=!h[i]}
            current[k]&=!(1<<i);
        }
        if embed(g,h,rest,used|(1<<i),&current,first_only,dst){
            valid=true;if first_only{return true}
        }
    }
    valid
}
#[derive(Default)]
struct Contacts{
    // Each bit in these masks corresponds to a position of this star.
    potential:U,
    receives:U,
    // Distinct subsets of this star induced by zero-excess roots.
    subsets:BTreeSet<U>,
}
impl Contacts{
    fn cap(&self)->i64{self.potential.count_ones() as i64}
    fn bounds(&self)->(i64,i64){
        (self.receives.count_ones() as i64,self.subsets.len() as i64)
    }
}
fn all_contacts(stars:&[Star])->Vec<Contacts>{
    let mut result:Vec<_>=stars.iter().map(|_|Contacts::default()).collect();
    let unrestricted=[ALL;21];
    for (i,g) in stars.iter().enumerate(){
        let all=excess(g)==0;
        for v in 0..21{
            let dom=ALL&!(g[v]|1<<v);
            for (j,h) in stars.iter().enumerate(){
                let reg=excess(h)==0;
                if !all && !reg && result[i].potential>>v&1!=0{continue}
                let mut found=BTreeSet::new();
                if embed(g,h,dom,0,&unrestricted,!all,&mut found){
                    result[i].potential|=1<<v;
                    if reg&&g[v].count_ones()==10{result[i].receives|=1<<v}
                    if all{result[j].subsets.extend(found)}
                }
            }
        }
    }
    for i in 0..stars.len(){
        println!("star {} low-side excess {} possible opposite positions {} zero bounds {:?}",i,excess(&stars[i]),result[i].cap(),result[i].bounds());
    }
    result
}

// Verify integer column norms and the resulting lower bounds on the
// internal mass. Input vectors, multipliers, counts and graph identifiers
// are untrusted. Compiled with checked arithmetic.
fn signed(g:&Star,i:usize,j:usize)->i128{
    if i==j{0}else if g[i]>>j&1==0{1}else{-1}
}
fn numbers(s:&str)->Vec<i128>{
    s.split_whitespace().map(|t|t.parse().unwrap()).collect()
}
fn grams(name:&str,stars:&[Star],price:i128,penalty:i128)->Vec<i64>{
    let file=std::fs::read_to_string(name).unwrap();
    let mut lines=file.lines();
    let mut caps=vec![];
    let mut total=0;
    for g in stars{
        let graph=numbers(lines.next().unwrap().strip_prefix("G ").unwrap());
        assert_eq!(graph,g.iter().map(|&v|i128::from(v)).collect::<Vec<_>>(),"wrong Gram graph");
        let n:usize=lines.next().unwrap().strip_prefix("W ").unwrap().parse().unwrap();
        assert!((1..=1024).contains(&n));
        total+=n;
        let mut linear=[0i128;21];let mut matrix=[[0i128;21];21];
        let mut base=0i128;
        for _ in 0..n{
            let v=numbers(lines.next().unwrap());
            assert!(v.len()==23&&(1..=1_000_000_000_000).contains(&v[0]),"invalid weight");
            assert!(v[1..].iter().all(|x|(-10000..=10000).contains(x)));
            let w=v[0];let b=v[22];
            let a=&v[1..22];
            // Pairwise dot products after subtracting known coordinates.
            // The final coordinate represents the all-ones row.
            let mut norm=23*b*b;
            for i in 0..21{
                let known:i128=(0..21).map(|j|signed(g,i,j)).sum();
                norm+=2*b*a[i]*(1-known);
                linear[i]+=4*w*b*a[i];
                for j in 0..21{
                    let removed:i128=(0..21).map(|k|signed(g,i,k)*signed(g,j,k)).sum();
                    norm+=a[i]*a[j]*((if i==j{45}else{0})-2-removed);
                    linear[i]-=4*w*a[i]*a[j]*signed(g,i,j);
                    if j<i{matrix[i][j]+=8*w*a[i]*a[j]}
                }
            }
            let parity=v[1..].iter().sum::<i128>().rem_euclid(2);
            base+=w*(norm-23*parity);
        }
        let lower=1.max(*matrix.iter().flatten().max().unwrap());
        let mut tests=vec![(lower,1i128)];
        for &v in &linear{
            for d in [price,price+penalty]{
                if -v>=d*lower{tests.push((-v,d))}
            }
        }
        let best=tests.into_iter().map(|(num,den)|{
            assert!(den>0&&num>0&&num>=den*lower);
            // Maximise over exactly the three possible signs at every vertex.
            let mut c=base*den;
            for &v in &linear{
                let t=den*v+price*num;
                c+=[0,t,-t-penalty*num].into_iter().max().unwrap()
            }
            i64::try_from(c.div_euclid(num)).unwrap()
        }).min().unwrap();
        caps.push(best);
    }
    assert_eq!(lines.next(),None);
    println!("{} checked {} vectors with bounds {:?}",name,total,caps);
    caps
}

// Independent replay of a family of linear contradictions.
// No optimizer or matrix library is required.
use std::collections::BTreeMap;

type Row=[i64;14];
type Profiles=[Vec<Row>;4];
#[derive(Clone,Copy)]
struct Root{graph:usize,o:i64,s:i64,l:i64}
fn roots(stars:&[Star],contacts:&[Contacts],r:i64,p:i64)->Vec<Root>{
    let mut out=Vec::new();
    for (i,g) in stars.iter().enumerate(){
        let l=excess(g);
        for extra in (0..=14).step_by(2){
            let s=l+extra;
            if s>r{continue}
            for o in 0..=(r-p).min(contacts[i].cap()){
                let t=o+p-(r+s)/2;
                if t<0 || t>=p || t+o>21 || 21-t-o>45-r{continue}
                let fmax=(r+l+3*s)/2-6-o;
                if fmax<0{continue}
                if fmax+o+19<5*(t-o){continue}
                out.push(Root{graph:i,o,s,l});
            }
        }
    }
    out
}
fn vectors(roots:&[Root],other_roots:&[Root],contacts:&[Contacts],r:i64,p:i64,
           a:i64,b:i64)->Profiles{
    let q=r-p;
    let mut groups:Profiles=std::array::from_fn(|_|vec![]);
    for side in 0..=1{
        let options=if side==0{roots}else{other_roots};
        let opposite=if side==0{q}else{p};
        for &Root{graph,o,s,l} in options{
            if s==0 && (b==0||side==1){continue}
            let mut v=Row::default();
            v[0]=s;
            v[1]=o;
            v[2]=s*s+2*s;
            if s==0{
                v[3]=1;v[4]=-1;
                v[12]=-(q-o);v[13]=-o;
            }
            if side==1{
                let (positions,subsets)=contacts[graph].bounds();
                v[12]=positions.min(o);
                v[13]=subsets.min(p-o);
                if v[12]+v[13]<a{continue}
            }
            v[6+side]=s.min(opposite-if side==1{a}else{0});
            v[8]=l.min(o);
            v[9]=(s-l).min(opposite-o);
            v[10]=-s;v[11]=s;
            groups[side].push(v)
        }
    }
    for x in (0..=r.min(16)).step_by(2){
        let mut v=Row::default();v[0]=x;v[2]=x*x;v[5]=-i64::from(x==0);
        groups[2].push(v)
    }
    groups[3].push(Row::default());
    for same in [false,true]{
        let mut v=Row::default();
        v[10]=1;v[11]=-2;
        if same{v[2]=-8}else{v[2]=8;v[6..=9].fill(-1)}
        groups[3].push(v);
    }
    groups
}
fn dot(a:&Row,b:&Row)->i64{
    a.iter().zip(b).map(|(x,y)|x*y).sum()
}
fn number(t:&mut std::str::SplitWhitespace)->i64{t.next().unwrap().parse().unwrap()}
fn certify(file:&str,stars:&[Star],contacts:&[Contacts]){
    let mut covered=BTreeSet::new();
    let mut weight=Vec::<Row>::new();
    let mut cache=BTreeMap::new();
    let mut cases=0;let mut empty=0;let mut margin=i64::MAX;
    for line in std::fs::read_to_string(file).unwrap().lines(){
        let mut t=line.split_whitespace();
        match t.next().unwrap(){
            "W"=>{
                let v:Row=std::array::from_fn(|_|number(&mut t));
                assert!(v.iter().all(|x|(-10_000_000..=10_000_000).contains(x)));
                assert!(v[3..].iter().all(|&x|x>=0),"negative multiplier");
                weight.push(v)
            },
            "P"=>{
                let r=number(&mut t);let p=number(&mut t);
                let a=number(&mut t);let b=number(&mut t);
                let key=number(&mut t);
                assert!((2..=44).contains(&r)&&r%2==0&&(1..=r).contains(&p));
                assert!((0..=p).contains(&a)&&(a..=p).contains(&b));
                let q=r-p;
                for z in a..=b{
                    assert!(z>0||p>=q);
                    assert!(covered.insert((r,p,z)),"duplicate case")
                }
                for sign in [p,q]{
                    cache.entry((r,sign)).or_insert_with(||roots(stars,contacts,r,sign));
                }
                let sets=vectors(&cache[&(r,p)],&cache[&(r,q)],contacts,r,p,a,b);
                let sizes=[p,q,45-r,3*r/2];
                let cap=match a{0=>45,1=>21,2..=11=>10,12..=22=>1,_=>0};
                let rhs=[3*r,p*q,48*r-(p-q)*(p-q),a,-b,-cap,0,0,0,0,-3*r/2,0,0,0];
                if key== -1{
                    assert!((0..3).any(|k|sizes[k]!=0&&sets[k].is_empty()),"false vacancy {}",line);
                    empty+=1;
                }else{
                    let w=&weight[usize::try_from(key).unwrap()];
                    let mut upper=0;
                    for (size,v) in sizes.iter().zip(sets.iter()){
                        if *size>0{
                            upper+=size*v.iter().map(|x|dot(w,x)).max().unwrap()
                        }
                    }
                    let gap=dot(w,&rhs)-upper;
                    assert!(gap>0,"nonpositive gap {} in {}",gap,line);
                    margin=margin.min(gap);
                }
                cases+=1;
            },
            _=>panic!("unknown record"),
        }
        assert!(t.next().is_none(),"trailing data")
    }
    let mut expected=0;
    for r in (2..=44).step_by(2){
        for p in 1..=r{
            for z in 0..=p{
                if z>0||2*p>=r{
                    assert!(covered.contains(&(r,p,z)),"uncovered ({},{},{})",r,p,z);
                    expected+=1
                }
            }
        }
    }
    assert_eq!(covered.len(),expected);
    println!("{} multiplier vectors {} grouped cases {} empty {} strict, smallest integer gap {}",
         weight.len(),cases,empty,cases-empty,margin);
    println!("VERIFIED all {} oriented (r,p,z) choices",expected);
}
fn main(){
    let stars=read_stars();
    let bounds=grams("rate5.cert",&stars,5,1);
    assert!(bounds.iter().all(|&a|a<=19),"Gram gap");
    let overlap=all_contacts(&stars);
    certify("choices.cert",&stars,&overlap);
}
