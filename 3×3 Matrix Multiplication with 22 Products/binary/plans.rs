mod space;
mod line484;
mod solve;
mod complete;
mod general;
mod plan;
fn main(){
  for s in std::env::args().skip(1){
    let i:usize=s.parse().unwrap();let q=general::setup(&general::annihilator(i),&[]);plan::report(&q)
  }
}
