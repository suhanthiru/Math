// A real 21-term witness for the same target exercises the whole path.
// At each node choose the symmetry representative used by the search.
// Test the selected masks separately by direct reconstruction.
fn transform_list(sol:&mut [(u16,u16)],g:&Sym){
    for (b,c) in sol{*b=g.l[*b as usize];*c=g.r[*c as usize]}
}
fn follow(d:&Data,f:&Frame,m:u64,sol:&mut [(u16,u16)],stab:&[usize]){
    for j in 1..128{
        let mut n=0;let mut v=[0;9];let mut mask=m;
        while mask!=0{
            let i=bnext(&mut mask);if d.root.active[i]>>j&1==0{continue}
            let (b,c)=sol[i];n+=1;
            v=plus(&v,&prod(b,c));
        }
        assert_eq!(v,f.info[j].val);
        assert_eq!(n,f.value(j));
        assert_eq!(f.tight>>j&1,(n as usize==mrank(&v)) as u128);
        if n<10{assert_eq!(f.slack>>j&1,(n as usize==mrank(&v)+1) as u128)}
    }
    if m==0{return}
    let (p,list)=f.choose(d,m);
    let (b,c)=sol[p];
    let mut h=None;let mut w=(b,c);
    for &g in stab{
        let s=&d.sym[g];let z=(s.l[b as usize],s.r[c as usize]);
        if z<w{w=z;h=Some(g)}
    }
    if let Some(g)=h{transform_list(sol,&d.sym[g])}
    assert!(list.contains(&w));
    let st=stab.iter().copied().filter(|&g|d.sym[g].l[w.0 as usize]==w.0&&d.sym[g].r[w.1 as usize]==w.1).collect::<Vec<_>>();
    let mut buf=vec![d.original[0];128];
    let y=f.step(d,p,w.0,w.1,&mut buf);
    follow(d,&y,m^(1<<p),sol,&st);
}
#[test]
fn real21(){
    let mut d=Data::new();
    let raw=include_str!("upper484.json").split("\"terms\"").nth(1).unwrap();
    let rows:Vec<usize>=raw.split(|c:char|!c.is_ascii_digit()).filter(|v|!v.is_empty()).map(|v|v.parse().unwrap()).collect();
    assert_eq!(rows.len(),63);
    let f=forms();let m=(1u64<<21)-1;
    let mut sol=vec![];
    for (i,t) in rows.chunks_exact(3).enumerate(){
        d.root.active[i]=f.iter().enumerate().map(|(j,&x)|(parity(t[0]&x) as u128)<<j).sum();
        sol.push((t[1] as u16,t[2] as u16))
    }
    // Independent control for a one-bit error.
    let mut bad=sol.clone();bad[0].0^=1;
    let wanted=|a:&Vec<(u16,u16)>|{
        (1..128).all(|j|{
            let mut mat=d.root.cols[j];
            for (i,&(b,c)) in a.iter().enumerate(){
                if d.root.active[i]>>j&1==1{mat=plus(&mat,&prod(b,c))}
            }
            mat==[0;9]
        })
    };
    assert!(wanted(&sol));assert!(!wanted(&bad));
    let (t,s)=d.root.stat(m);let mut out=vec![];
    let (p,n)=d.root.select(m,t,s,&mut out);assert!(n>0);
    let (b,c)=sol[p];
    let mut h=None;let mut w=(b,c);
    for (j,g) in d.sym.iter().enumerate(){
        let q=(g.l[b as usize],g.r[c as usize]);
        if q<w{w=q;h=Some(j)}
    }
    if let Some(j)=h{transform_list(&mut sol,&d.sym[j])}
    let v=d.root.pairs.iter().position(|&x|x==w).unwrap();
    assert_eq!(out[v/64]>>(v%64)&1,1);
    let next=m^(1<<p);let g=Frame::fill(&d,next,p,v);
    follow(&d,&g,next,&mut sol,&d.sub[v]);
}
#[test]
fn matrix_control(){
    let d=Data::new();let mut seed=127897381781726456u64;
    let mut gen=||{seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;seed as u16&511};
    let mut hist=[0;10];
    for n in 0..5000{
        let mut r=[0;9];
        for _ in 0..n%15{r=plus(&r,&prod(gen(),gen()))}
        let e=Eq::make(r,&d.ker);
        hist[e.rank as usize]+=1;assert_eq!(e.rank as usize,mrank(&r));
        let mut cols=[false;512];let mut rows=[false;512];
        let mv=|x:u16|r.iter().enumerate().filter(|&(j,_)|x>>j&1==1).fold(0,|s,(_,y)|s^y);
        for x in 0..512{
            let y=mv(x as u16);
            cols[y as usize]=true;
            let z:usize=r.iter().enumerate().map(|(j,&a)|(parity(a as usize&x) as usize)<<j).sum();
            rows[z]=true
        }
        for j in 0..512{
            assert_eq!(e.b.member(j),cols[j as usize]);
            assert_eq!(e.c.member(j),rows[j as usize]);
            if e.b.member(j){assert_eq!(mv(e.preim(j)),j)}
        }
        for _ in 0..50{
            let (b,c)=(gen(),gen());
            let drop=e.b.member(b)&&e.c.member(c)&&parity((e.preim(b)&c) as usize);
            let rise=!e.b.member(b)&&!e.c.member(c);
            assert_eq!(mrank(&plus(&r,&prod(b,c)))+drop as usize,e.rank as usize+rise as usize);
        }
    }
    assert!(hist.iter().all(|&x|x>0))
}

