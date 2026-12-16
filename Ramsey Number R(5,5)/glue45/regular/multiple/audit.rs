mod census;
fn main(){
    let now=std::time::Instant::now();
    let x=census::read_cases("triple.rows");
    census::verify(&x);
    println!("census seconds {:.1}",now.elapsed().as_secs_f64());
}
