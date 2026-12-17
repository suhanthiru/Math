use super::*;
#[test]
fn crossed_group(){
    // A group at y=2 may have changed its first basis. The two possible
    // third factors for p at y must both survive this reduction.
    let mut f=[[0;3];17];
    f[0]=[6,1,8];f[1]=[6,2,16];f[2]=[5,2,32];
    let g=Component{mask:7,all:vec![
        Cell{a:6,b:vec![1,2],m:vec![1,2],index:0},
        Cell{a:5,b:vec![2],m:vec![4],index:0},
        Cell{a:3,b:vec![2],m:vec![6],index:0},
    ]};
    let all=variants(&f,&g,0);
    let w=all.iter().find(|q|q.f.atoms.iter().any(|&p|p==(1,8))&&q.f.atoms.iter().filter(|t|t.0==2).count()==2).unwrap();
    assert!(w.f.cand.contains(&(1,16))&&w.f.cand.contains(&(1,48)));
    assert!(!w.f.cand.contains(&(1,32)));
}
fn actual()->(Batch,Input){
    let raw=std::fs::read("leafall.bin").unwrap();
    let(t,f)=row(&raw[..104]);let v=Input::new(t);
    let mut z=Batch::new(64,24);
    let mut a=FVariant{atoms:f.iter().map(|&[_,b,c]|(b,c)).collect(),cand:vec![(1,2)]};
    assert!(z.add(&a));
    for i in 0..17{for j in 0..i{
        if f[i][0]==f[j][0]{
            a.atoms[i].0^=a.atoms[j].0;
            a.atoms[j].1^=a.atoms[i].1;
            if !z.add(&a){break}
        }
    }}
    assert!(z.fs.len()>=3);for g in &z.fs{v.audit(g)}
    (z,v)
}
#[test]
fn direct_kernels(){
    let (z,v)=actual();let k=cheap(&z);let mut s=Cnt::default();let mut c=Counts::default();
    let mut hits=vec![];let mut one=0;let mut two=0;let mut neg=0;
    for d in [4,5,6]{
        let g=Kernel::new(&z,&Kernel::parts(d),d);
        for (i,f)in z.fs.iter().enumerate(){
            let add=f[0]^f[5]^f[13];let mask=1u64<<i;
            let mut e=[0usize;9];
            for y in [add^atom(277,331),add^atom(13,41)^atom(22,17),v.lt[3]^atom(7,31)]{
                let mut os=false;let mut ds=vec![];let mut q=y;
                for n in 0usize..1<<17{
                    if n>0{q^=f[n.trailing_zeros()as usize]}
                    e.fill(0);
                    let mut r=0;
                    for k in 0..9{r+=r9((q>>(9*k))as usize&511,&mut e);if r>2{break}}
                    if r==1{os=true}
                    if r==2{ds.push(q)}
                }
                ds.sort_unstable();g.scan(y,&mut hits,mask,&mut c);
                assert_eq!(hits.iter().map(|h|h.x).collect::<Vec<_>>(),ds);
                assert_eq!(os,check_one(&k,y,mask,&mut s).is_some());
                one+=os as usize;two+=ds.len();neg+=(!os&&ds.is_empty())as usize
            }
        }
    }
    assert!(one>0&&two>0&&neg>0)
}
#[test]
fn planted_restoration(){
    // Synthetic affine equations over a genuine quotient pair span.
    // These three modified targets are deliberately not the trace tensor.
    let (z,mut v)=actual();
    let mut c=Counts{batches:1,..Counts::default()};let mut s=Cnt::default();
    let d=D{probes:(4..=6).map(Kernel::parts).collect(),cut:19,audit:0,only:0,mode:2};
    let q=atom(1,2);let f=z.fs[0];
    let x=[atom(77,25),atom(90,90)];let y=[atom(31,30),atom(91,52)];
    v.lt[1]=x[0]^x[1]^q^f[5];v.lt[2]=y[0]^y[1]^q^f[1]^f[9];
    v.lt[4]=x[0]^y[1]^atom(101,320)^f[14];
    for j in [3,5,6,7]{v.lt[j]=v.lt[j&j.wrapping_neg()]^v.lt[j&(j-1)]}
    assert!(process(&z,&v,&mut c,&mut s,&d));
    assert!(s.both>0&&s.tail>0)
}
