use std::fs;use std::time::Instant;
include!("../common.rs");
mod cores;
fn main(){
    let clock=Instant::now();let file=fs::read_to_string("../../upper/r45_24.g6").unwrap();
    let lines:Vec<_>=file.lines().collect();
    let args=std::env::args().collect::<Vec<_>>();
    let step=args[1].parse::<usize>().unwrap();let jobs=args[2].parse::<usize>().unwrap();
    let n=std::thread::scope(|s|{
        let mut handles=vec![];
        for j in 0..jobs{
            let lines=&lines;
            handles.push(s.spawn(move||{
                let mut n=0;
                for i in (j*step..lines.len()).step_by(jobs*step){
                    let blue=decode(lines[i]);let red=blue.complement();
                    cores::find(&blue,&red,|v|{
                        assert_eq!(Bits(v).map(|i|(blue.row[i]&v).count_ones()).sum::<u32>(),120);
                        n+=1;
                    });
                }
                n
            }));
        }
        handles.into_iter().map(|h|h.join().unwrap()).sum::<u64>()
    });
    println!("step {step} marks {n} {:.2?}",clock.elapsed());
}
