//! Independent verification of the catalogue filter. Read graph6 from stdin.
//! Each cycle is discovered when its LAST edge arrives in graph6 order.
//! No dependencies or code shared with screen.rs or rotation.rs.
use std::io::{self,Write,BufRead};
const B:usize=42;
fn audit(s:&[u8],list:&mut Vec<(u64,u64)>)->u64 {
    let n=usize::from(s[0])-63;
    assert!(n<=B);
    let mut near=[0u64;B];
    let mut degrees=[0usize;B];
    let mut incidence=[0u64;B];
    let mut id=[[0u64;B];B];
    let mut rem=0u32;
    let mut p=1;
    let mut k=0;
    let mut m=0;
    list.clear();
    for i in 1..n {
        while k<i {
            rem=rem*64+u32::from(s[p])-63;
            k+=6; p+=1;
            // extract a whole partial row before it exceeds 24 occupied bits
            if k>=24 {break}
        }
        let mut j=0;
        while j<i {
            let l=(i-j).min(k);
            k-=l;
            let mut word=rem>>k;
            rem &= (1<<k)-1;
            while word>0 {
                let b=31-word.leading_zeros() as usize;
                let x=j+l-1-b;
                word-=1<<b;
                let tag=1u64<<m; m+=1;
                assert_eq!(near[x]&near[i],0,"input triangle");
                // New edge i--x. Find old paths i--a--b--x and i--a--b--c--x.
                let mut first=near[i];
                while first!=0 {
                    let a=first.trailing_zeros() as usize;
                    first &= !(1<<a);
                    let mut second=near[a] & !(1<<i);
                    while second!=0 {
                        let b=second.trailing_zeros() as usize;
                        second &= !(1<<b);
                        let path=tag|id[i][a]|id[a][b];
                        let sites=(1u64<<i)|(1<<x)|(1<<a)|(1<<b);
                        if near[x]&(1<<b)!=0 {list.push((sites,path|id[b][x]));}
                        let mut last=near[x]&near[b];
                        while last!=0 {
                            let c=last.trailing_zeros() as usize;
                            last&=!(1<<c);
                            list.push((sites|(1<<c),path|id[b][c]|id[c][x]));
                        }
                    }
                }
                near[i]|=1<<x; near[x]|=1<<i;
                degrees[x]+=1; degrees[i]+=1;
                id[i][x]=tag; id[x][i]=tag;
                incidence[i]|=tag; incidence[x]|=tag;
            }
            j+=l;
            if j<i && k==0 {rem=u32::from(s[p])-63;p+=1;k=6;}
        }
    }
    assert!(rem==0 && p==s.len() && degrees[..n].iter().all(|d|*d==3));
    let mut candidates=(1u64<<m)-1;
    for i in 0..list.len(){
        let (v,e)=list[i];
        assert!(v.count_ones()==e.count_ones() && matches!(e.count_ones(),4|5));
        for &(w,f) in &list[..i] {
            let common=e&f;
            if common.count_ones()<2 {continue}
            let mut possible=0;
            let mut both=v|w;
            while both!=0 {
                let j=both.trailing_zeros() as usize;
                possible|=incidence[j]; both-=1<<j;
            }
            possible &= candidates;
            // Test one edge at a time using membership of each endpoint.
            let mut in_union=v|w;
            while in_union!=0 {
                let j=in_union.trailing_zeros() as usize;
                in_union-=1<<j;
                let mut js=near[j] & in_union;
                while js!=0 {
                    let h=js.trailing_zeros() as usize;
                    js-=1<<h;
                    let bit=id[j][h];
                    if (v>>j)&1==(v>>h)&1 && (w>>j)&1==(w>>h)&1 &&
                       (common & !bit).count_ones()>=2 {
                        possible &= !bit;
                    }
                }
            }
            candidates=possible;
            if candidates==0 {return 0}
        }
    }
    candidates
}
fn main(){
    let mut stdout=io::BufWriter::new(io::stdout().lock());
    let mut stdin=io::stdin().lock();
    let mut bytes=Vec::new();
    let mut list=Vec::with_capacity(50);
    let mut count=0u64; let mut kept=0u64; let mut total=0u64;
    loop {
        bytes.clear();
        if stdin.read_until(10,&mut bytes).unwrap()==0 {break}
        while bytes.last()==Some(&10)||bytes.last()==Some(&13) {bytes.pop();}
        let m=audit(&bytes,&mut list);
        count+=1;
        total+=u64::from(bytes[0]-63)*3/2;
        if m>0 {
            kept+=m.count_ones() as u64;
            stdout.write_all(&bytes).unwrap();
            writeln!(&mut stdout," {:x}",m).unwrap();
        }
    }
    stdout.flush().unwrap();
    eprintln!("{count} {total} {kept}");
}
