mod space;
mod line484;
use std::io::{BufWriter,Write};
fn main(){
  let start=std::time::Instant::now();
  let p=line484::prepare();line484::summary(&p);
  let args:Vec<String>=std::env::args().skip(1).collect();
  let i:usize=args[0].parse().unwrap();let j:usize=args[1].parse().unwrap();
  let mut out=args.get(2).map(|s|BufWriter::new(std::fs::File::create(s).unwrap()));
  let mut total=0;
  for idx in i..j.min(p.tiles.len()){
    let c=p.generate(idx,|w|{
      if let Some(b)=out.as_mut(){b.write_all(&w.to_le_bytes()).unwrap()}
      true
    });total+=c.valid;
    println!("{} {} {} {} {} {} {:016x} {:.3}",idx,p.tiles[idx].d,c.outer,c.weights,c.valid,c.orbit,c.digest,start.elapsed().as_secs_f64());
  }
  if let Some(b)=out.as_mut(){b.flush().unwrap()}
  println!("total {}",total)
}
