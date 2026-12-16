//! Matchings-only verification of the order <= 22 survey.
//! Reads the tab-separated rows, independently decodes the graph,
//! checks the recorded initial assignment by incidence, and computes all
//! deletion decisions by the parity of the complementary cycles.
//! No flow search, smoothing or calls to census.rs.
use std::io::{self, BufRead};

const N: usize = 22;
#[derive(Default)]
struct Input {
    adj: [u32;N],
    id: [[u8;N];N],
    m: usize, n: usize, bip: bool, girth: usize,
}
fn digits(x: u32) -> impl Iterator<Item=usize> {
    let mut m=x;
    std::iter::from_fn(move || if m==0 {None} else {
        let i=m.trailing_zeros() as usize;
        m ^= 1<<i;
        Some(i)
    })
}
impl Input {
    fn read(s:&str, f:&str) -> Self {
        let n=usize::from(s.as_bytes()[0]-63);
        assert!((4..=N).contains(&n) && n%2==0);
        let mut a=Input{n,..Default::default()};
        let mut marks=[0u8;N];
        let mut bits=s.bytes().skip(1).flat_map(|x|{
            assert!((63..=126).contains(&x));
            (0..6).rev().map(move |i|(x-63)&(1<<i)!=0)
        });
        for j in 0..n {
            for i in 0..j {
                if !bits.next().unwrap() {continue;}
                a.adj[i]|=1<<j;a.adj[j]|=1<<i;
                a.id[i][j]=a.m as u8;a.id[j][i]=a.m as u8;
                if f!="-" {
                    let c=f.as_bytes()[a.m]-b'0';
                    assert!((1..=3).contains(&c));
                    marks[i]|=1<<c;marks[j]|=1<<c;
                }
                a.m+=1;
            }
        }
        assert!(s.len()==1+(n*(n-1)/2).div_ceil(6) && !bits.any(|x|x));
        assert!(a.adj[..n].iter().all(|m|m.count_ones()==3));
        assert!(f=="-"||(f.len()==a.m&&marks[..n].iter().all(|&x|x==14)));
        // Distances from each root. A non-tree edge gives a closed walk
        // of length dist(u)+dist(v)+1, containing a circuit.
        a.bip=true;a.girth=n+1;
        for r in 0..n {
            if r>0 && a.girth==3 {break;}
            let mut d=[N+1;N];d[r]=0;
            let mut parent=[N;N];
            let mut q=[0;N];q[0]=r;
            let (mut h,mut t)=(0,1);
            while h<t {
                let u=q[h];h+=1;
                if r>0 && 2*d[u]+1>=a.girth {break;}
                for v in digits(a.adj[u]) {
                    if d[v]>N {
                        d[v]=1+d[u];parent[v]=u;q[t]=v;t+=1;
                    }else if parent[u]!=v && parent[v]!=u {
                        a.girth=a.girth.min(d[u]+d[v]+1);
                        if d[u]==d[v] {a.bip=false;}
                    }
                }
            }
            if r==0 {assert_eq!(t,n);}
        }
        a
    }
    fn forest(&self, set:u64) -> bool {
        let mut seen=0u32;
        for u in 0..self.n {
            if seen>>u&1!=0 {continue;}
            let mut todo=1u32<<u;let mut s=0;let mut incid=0;
            seen|=todo;
            while todo!=0 {
                let a=todo.trailing_zeros() as usize;todo^=1<<a;s+=1;
                for v in digits(self.adj[a]) {
                    if set>>self.id[a][v]&1==0 {continue;}
                    incid+=1;
                    if seen>>v&1==0 {todo|=1<<v;seen|=1<<v;}
                }
            }
            if incid>=2*s {return false;}
        }
        true
    }
}
#[derive(Default)]
struct Found {
    count:u64, even:u64, normalized:u64, chords:u64, any:u64, odd:u64,
}
fn visit(a:&Input, free:u32, mates:&mut [usize;N], mask:u64, f:&mut Found) {
    if free!=0 {
        // Start with a vertex of minimum positive residual degree, quitting
        // immediately if any examined vertex is isolated.
        let mut deg=4; let mut u=0;
        for i in digits(free) {
            let k=(free&a.adj[i]).count_ones();
            if k==0 {return;}
            if k<deg {deg=k;u=i;if deg==1 {break;}}
        }
        for v in digits(free&a.adj[u]) {
            mates[u]=v;mates[v]=u;
            visit(a,free^(1<<u)^(1<<v),mates,mask|(1<<a.id[u][v]),f)
        }
        return;
    }
    f.count+=1;
    let mut unseen=(1u32<<a.n)-1;
    let mut odd=0;let mut ends=0u32;let mut cycles=0;
    let mut chords=0u64;
    while unseen!=0 {
        let mut comp=0u32;
        let mut u=unseen.trailing_zeros() as usize;
        loop {
            comp|=1<<u;
            if comp>>mates[u]&1!=0 {chords|=1<<a.id[u][mates[u]];}
            let next=a.adj[u] & !(comp|(1<<mates[u]));
            if next==0 {break;}
            u=next.trailing_zeros() as usize;
        }
        if comp.count_ones()%2==1 {ends|=comp;odd+=1;}
        cycles+=1;
        unseen^=comp;
    }
    f.any|=chords;
    if odd==0 {
        f.even+=1;f.normalized+=1u64<<(cycles-1);f.chords|=chords;
    } else if odd==2 {
        let mut touching=0;
        for u in digits(ends) {
            if ends>>mates[u]&1!=0 {touching|=1<<a.id[u][mates[u]];}
        }
        f.odd|=mask&touching&!chords;
    }
}
fn main() {
    let mut stats=[[0u64;15];N+1];
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let mut cols=line.split('\t');
        let [g,b,d,x,m,wc,bc]=std::array::from_fn(|_|cols.next().unwrap());
        let a=Input::read(g,x);
        assert_eq!(a.girth,d.parse::<usize>().unwrap(),"{g}");
        assert_eq!(a.bip,b=="1","{g}");
        let mut f=Found::default();
        visit(&a,(1<<a.n)-1,&mut [0;N],0,&mut f);
        let s=&mut stats[a.n];
        s[0]+=1;s[1]+=f.count;s[2]+=f.even;
        assert_eq!(f.normalized%3,0);
        s[3]+=f.normalized/3;
        assert_eq!(f.even>0,x!="-","{g}");
        if f.even==0 {assert!(m=="-"&&wc=="-"&&bc=="-");continue;}
        let white=f.chords|f.odd;
        let black=((1<<a.m)-1)^white;
        assert_eq!(white,u64::from_str_radix(m,16).unwrap(),"{g}");
        assert_eq!(a.forest(white),wc=="0","{g}");
        assert_eq!(a.forest(black),bc=="0","{g}");
        s[4]+=1;s[5]+=a.m as u64;
        s[6]+=white.count_ones() as u64;s[7]+=f.chords.count_ones() as u64;
        s[8]+=f.odd.count_ones() as u64;
        s[9]+=(white&!f.chords).count_ones() as u64;
        s[10]+=(white&!f.any).count_ones() as u64;
        s[11]+=(white!=f.chords) as u64;s[12]+=(white&!f.any!=0) as u64;
        s[13]+=(black&f.any).count_ones() as u64;
        s[14]+=a.forest(f.chords) as u64;
    }
    println!("n,graphs,perfect_matchings,even_complements,tait_up_to_names,colorable,edges,white,bicolored_chord,odd_pair,white_no_bicolored_chord,white_no_chord,graphs_white_no_bicolored_chord,graphs_white_no_chord,black_chord,graphs_without_cycle_of_bicolored_chords");
    for (n,s) in stats.iter().enumerate().filter(|(_,s)|s[0]>0) {
        print!("{n}"); for v in s {print!(",{v}");} println!();
    }
}
