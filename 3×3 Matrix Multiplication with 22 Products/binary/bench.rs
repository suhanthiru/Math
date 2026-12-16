mod space;
mod line484;
mod solve;
mod complete;
use complete::*;
fn main(){
    let args:Vec<String>=std::env::args().skip(1).collect();
    let st=std::time::Instant::now();
    let d=Data::new();println!("built {:?}",st.elapsed());
    let (mut profiles,mut nodes,mut unknown,mut sat)=(0u64,0u64,0u64,0u64);
    let mut hist=[0u64;21];let mut tries=[0u64;32];
    let mut index=0u64;let mut samples=vec![];
    let (skip,count,stride,limit)=(args[1].parse::<u64>().unwrap(),args[2].parse::<u64>().unwrap(),args[3].parse::<u64>().unwrap(),args[4].parse::<u64>().unwrap());
    let st=std::time::Instant::now();
    solve::each_bin(&args[0],|m|{
        let i=index;index+=1;if i<skip||(i-skip)%stride!=0{return true}
        let v=Search::solve(&d,m,limit);
        if v.sat{
            if sat<2 {println!("sat {} {} {:?}",i,m,v.present(m))}
            sat+=1
        }
        nodes+=v.nodes;profiles+=1;
        tries[v.nodes.ilog2() as usize]+=1;
        if v.stopped{unknown+=1;if samples.len()<8{samples.push((i,m,v.depth))}}
        for j in 0..21{hist[j]+=v.hist[j]}
        if profiles%100000==0{println!("{} nodes {} unknown {} sat {} {:?}",profiles,nodes,unknown,sat,st.elapsed())}
        profiles<count
    });
    println!("{} profiles {} nodes {} unknown {} sat {:?}, {:.3} us/node\n{:?}\n{:?}\n{:?}",profiles,nodes,unknown,sat,st.elapsed(),st.elapsed().as_secs_f64()*1e6/nodes as f64,hist,tries,samples);
}
