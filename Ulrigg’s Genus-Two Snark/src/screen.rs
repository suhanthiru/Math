//! Filter marked edges using forced small faces. Input graph6, output graph6 + mask.
//! Compile e.g. rustc --edition 2021 -O src/screen.rs -o work/screen
use std::io::{self,BufRead,Write};
const N:usize=42;

fn screen(b:&[u8], cycles:&mut Vec<(u64,u64)>) -> u64 {
    let n=(b[0]-63) as usize;
    assert!((6..=N).contains(&n) && n%2==0);
    assert_eq!(b.len(),1+(n*(n-1)/2).div_ceil(6));
    let mut nb=[0u64;N];
    let mut inc=[0u64;N];
    let (mut x,mut y,mut bit)=(0,1,1u64);
    for &c in &b[1..] {
        assert!((63..=126).contains(&c));
        let mut a=c-63;
        if a==0 {
            x+=6;
            while x>=y { x-=y; y+=1; }
        } else {
            for _ in 0..6 {
                if a & 32 !=0 {
                    assert!(y<n && bit!=0);
                    nb[x]|=1<<y; nb[y]|=1<<x;
                    inc[x]|=bit; inc[y]|=bit;
                    bit<<=1;
                }
                a<<=1;
                x+=1; if x==y {x=0;y+=1;}
            }
        }
    }
    assert_eq!(bit,1<<(3*n/2));
    let mut reachable=1u64;
    let mut todo=1u64;
    while todo!=0 {
        let i=todo.trailing_zeros() as usize;
        todo&=todo-1;
        let p=nb[i];
        assert_eq!(p.count_ones(),3);
        todo|=p & !reachable;
        reachable|=p;
    }
    assert_eq!(reachable,(1<<n)-1);
    let mut ok=bit-1;
    cycles.clear();
    // For each least vertex v choose two larger neighbors x<y.
    // Complete v-x-a(-b)-y-v. No chords are possible by triangle freeness.
    for v in 0..n {
        let hi=!((2u64<<v)-1);
        let mut p=nb[v]&hi;
        while p!=0 {
            let x=p.trailing_zeros() as usize; p&=p-1;
            let mut q=p;
            while q!=0 {
                let y=q.trailing_zeros() as usize; q&=q-1;
                assert!(nb[x]&(1<<y)==0,"triangle");
                let mut l=nb[x]&hi;
                let r=nb[y]&hi;
                let fixed=inc[v]^inc[x]^inc[y];
                let ends=inc[v]|inc[x]|inc[y];
                while l!=0 {
                    let a=l.trailing_zeros() as usize; l&=l-1;
                    // For a 4-cycle take b absent. For a 5-cycle b is
                    // a common neighbor of a and y.
                    let mut choices=(nb[a]&r) | (r&(1<<a));
                    while choices!=0 {
                        let b=choices.trailing_zeros() as usize; choices&=choices-1;
                        let extra=if a==b {0} else {inc[b]};
                        let boundary=fixed^inc[a]^extra;
                        let interior=(ends|inc[a]|extra) & !boundary;
                        for &(e,c) in cycles.iter(){
                            let common=e&interior;
                            match common.count_ones(){
                                0|1=>{},
                                2=>ok &= boundary|c|common,
                                _=>ok &= boundary|c,
                            }
                        }
                        cycles.push((interior,boundary));
                    }
                }
            }
        }
    }
    ok
}

fn main(){
    let mut lines=io::stdin().lock();
    let mut out=io::BufWriter::new(io::stdout().lock());
    let mut cycles=Vec::new();
    let mut buf=Vec::new();
    let mut rows=0u64;
    let mut kept=0u64;
    let mut total=0u64;
    loop {
        buf.clear();
        if lines.read_until(b'\n',&mut buf).unwrap()==0 {break}
        while matches!(buf.last(),Some(b'\r'|b'\n')){buf.pop();}
        let mask=screen(&buf,&mut cycles);
        total+=(buf[0]-63) as u64*3/2;
        rows+=1;
        if mask!=0 {
            kept+=mask.count_ones() as u64;
            writeln!(out,"{} {:x}",std::str::from_utf8(&buf).unwrap(),mask).unwrap();
        }
    }
    out.flush().unwrap();
    eprintln!("{rows} {total} {kept}");
}
