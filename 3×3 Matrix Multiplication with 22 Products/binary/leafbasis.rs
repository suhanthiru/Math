// Given a simple basis of an A x B subspace, consider its simple
// points, and group by the B direction. A reduced basis for equal B
// preserves both the input span and the B x C span for the next lift.
#[derive(Clone,Copy,Debug)]
struct Candidate{a:usize,b:usize,m:usize}
fn ordered(v:&[usize])->Vec<usize>{
    let mut a=vec![0];
    for &u in v{let n=a.len();for j in 0..n{a.push(a[j]^u)}}
    a
}
fn points(g:&Component)->Vec<Candidate>{
    let mut p=vec![];
    for c in &g.all{
        let bs=ordered(&c.b);let ms=ordered(&c.m);
        for j in 1..bs.len(){
            p.push(Candidate{a:c.a,b:bs[j],m:ms[j]})
        }
    }
    p.sort_by_key(|q|(q.b,q.a));
    p
}
fn same(x:usize,y:usize)->bool{
    (x>>y.ilog2()&1==0)&&(y>>x.ilog2()&1==0)
}
fn choose(v:&[Candidate],k:usize,e:[usize;18],set:&mut Vec<Candidate>,f:&mut impl FnMut(&[Candidate])){
    if k==0{f(set);return}
    if v.len()<k{return}
    'trial:for i in 0..=v.len()-k{
        let t=v[i];
        for s in set.iter().rev(){
            if s.b!=t.b{break}
            if !same(s.a,t.a){continue 'trial}
        }
        let mut u=e;
        if !push(&mut u,t.m){continue}
        set.push(t);choose(&v[i+1..],k-1,u,set,f);set.pop();
    }
}
fn paired(s:&Full,v:&[Candidate])->Vec<Pair>{
    // Write the old basis in terms of the selected columns. Solve simultaneously.
    let mut l=[(0usize,0usize);17];let mut c=[0;17];
    for (j,h)in v.iter().enumerate(){
        let mut m=h.m;let mut z=1usize<<j;
        while m!=0{
            let k=m.trailing_zeros()as usize;
            if l[k].0==0{l[k]=(m,z);break}
            m^=l[k].0;z^=l[k].1
        }
        assert!(m!=0)
    }
    for i in (0..17).rev(){
        let(mut y,mut z)=l[i];if y==0{continue}
        y&=y-1;
        while y!=0{
            let k=y.trailing_zeros()as usize;y&=y-1;
            z^=l[k].1
        }
        l[i].1=z;
        while z!=0{c[z.trailing_zeros()as usize]^=s[i][2];z&=z-1}
    }
    let ans=v.iter().enumerate().map(|(i,h)|{assert!(c[i]>0);(h.b,c[i])}).collect();
    ans
}
fn fkey(d:&[Pair])->Vec<M>{
    let mut p=[0;81];let mut z=0u128;
    for &(b,c) in d{
        let mut v=atom(b,c);
        while v!=0{
            let i=v.trailing_zeros()as usize;
            if p[i]==0{p[i]=v;z|=1<<i;break}
            v^=p[i]
        }
    }
    assert_eq!(z.count_ones()as usize,d.len());
    let mut r=Vec::with_capacity(d.len());
    while z!=0{
        let k=z.trailing_zeros()as usize;z&=z-1;
        for y in &mut r{if *y>>k&1!=0{*y^=p[k]}}
        r.push(p[k])
    }
    r
}
fn leaves(f:&Full,g:&Component)->(usize,Vec<Vec<Pair>>){
    let p=points(g);
    for q in &p{
        let mut v=0;let mut h=q.m;
        while h!=0{let [a,b,_]=f[h.trailing_zeros()as usize];v^=av(a,b);h&=h-1}
        assert_eq!(v,av(q.a,q.b))
    }
    let dim=g.mask.count_ones()as usize;
    let mut vals=vec![];let mut count=0;
    let mut seen=std::collections::HashSet::new();
    choose(&p,dim,[0;18],&mut vec![],&mut |u|{
        let t=paired(f,u);count+=1;
        if seen.insert(fkey(&t)){vals.push(t)}
    });
    assert!(!vals.is_empty());
    (count,vals)
}

