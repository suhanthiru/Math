const LIMIT:i32=18;
include!("catalog.rs");
use std::fmt::Write;
fn main(){
    let mut set=Classes::new();
    let mut lines=Vec::new();
    for filename in std::env::args().skip(1){
        let mut rows=0;
        for text in std::fs::read_to_string(&filename).unwrap().lines(){
            let line:Vec<u32>=text.split_whitespace().map(|x|x.parse().unwrap()).collect();
            let n=line[0] as usize;
            let mut g=Graph{n,..Default::default()};g.row[..n].copy_from_slice(&line[4..]);
            g.ok();
            assert!(!g.clique(mask(n),4)&&!g.complement().clique(mask(n),5));
            assert!((0..n).all(|v|Bits(g.row[v]).map(|w|(g.row[w]&g.row[v]).count_ones()).sum::<u32>()>=36));
            rows+=1;
            if insert(&mut set,g){
                let mut raw=format!("{}",n);
                for z in &g.row[..n]{write!(&mut raw," {}",z).unwrap()}
                lines.push((g.edges(),g.triangles(),raw));
            }
        }
        println!("{} {} labelled {} cumulative unique",filename,rows,size(&set))
    }
    lines.sort();let mut result=String::new();
    for (i,(e,t,q)) in lines.iter().enumerate(){println!("id {} edges {} triangles {}",i,e,t);writeln!(&mut result,"{}",q).unwrap()}
    std::fs::write("discovery18.txt",result).unwrap();
}
