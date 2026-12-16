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
        assert_eq!(graph,g.iter().map(|&v|i128::from(v)).collect::<Vec<_>>());
        let n:usize=lines.next().unwrap().strip_prefix("W ").unwrap().parse().unwrap();
        assert!((1..=1024).contains(&n));
        total+=n;
        let mut linear=[0i128;21];let mut matrix=[[0i128;21];21];
        let mut base=0i128;
        for _ in 0..n{
            let v=numbers(lines.next().unwrap());
            assert!(v.len()==23&&(1..=1_000_000_000_000).contains(&v[0]));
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
