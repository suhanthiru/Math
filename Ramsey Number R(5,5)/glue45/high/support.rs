// Independent replay of a family of linear contradictions.
// No optimizer or matrix library is required.
use std::collections::BTreeMap;

type Row=[i64;14];
type Profiles=[Vec<Row>;4];
#[derive(Clone,Copy)]
struct Root{graph:usize,o:i64,s:i64,l:i64}
struct Rule{price:i64,penalty:i64,cap:Vec<i64>}
fn roots(stars:&[Star],contacts:&[Contacts],rules:&[Rule],r:i64,p:i64,high:i64)->Vec<Root>{
    let mut out=Vec::new();
    for (i,g) in stars.iter().enumerate(){
        let l=excess(g);
        for extra in (0..=high).step_by(2){
            let s=l+extra;
            if s>r{continue}
            for o in 0..=(r-p).min(contacts[i].cap()){
                let t=o+p-(r+s)/2;
                if t<0 || t>=p || t+o>21 || 21-t-o>45-r{continue}
                let fmax=(r+l+3*s)/2-6-o;
                if fmax<0{continue}
                if rules.iter().any(|rule|
                    fmax+rule.penalty*o+rule.cap[i]<rule.price*(t-o)
                ){continue}
                out.push(Root{graph:i,o,s,l});
            }
        }
    }
    out
}
fn vectors(roots:&[Root],other_roots:&[Root],contacts:&[Contacts],r:i64,p:i64,
           a:i64,b:i64,neutral:i64,use_j:bool)->Profiles{
    let q=r-p;
    let mut zero=Vec::new();
    for v in roots{
        if v.s==0 && b>0 && !zero.contains(&v.graph){zero.push(v.graph)}
    }
    let limits:Vec<_>=contacts.iter().map(|c|c.bounds(&zero)).collect();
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
                let (positions,subsets)=limits[graph];
                v[12]=positions.min(o);
                v[13]=if use_j{subsets.min(p-o)}else{p-o};
                if v[12]+v[13]<a{continue}
            }
            v[6+side]=s.min(opposite-if side==1{a}else{0});
            v[8]=l.min(o);
            v[9]=(s-l).min(opposite-o);
            v[10]=-s;v[11]=s;
            groups[side].push(v)
        }
    }
    for x in (0..=r.min(neutral)).step_by(2){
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
fn certify(file:&str,stars:&[Star],contacts:&[Contacts],rules:&[Rule],
           high:i64,neutral:i64,use_j:bool,cap_zero:bool){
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
                assert!(v[3..].iter().all(|&x|x>=0));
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
                    cache.entry((r,sign)).or_insert_with(||roots(stars,contacts,rules,r,sign,high));
                }
                let sets=vectors(&cache[&(r,p)],&cache[&(r,q)],contacts,r,p,a,b,neutral,use_j);
                let sizes=[p,q,45-r,3*r/2];
                let cap=if !cap_zero{45}else{match a{0=>45,1=>21,2..=11=>10,12..=22=>1,_=>0}};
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
