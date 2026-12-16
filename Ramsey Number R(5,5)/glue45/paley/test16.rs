include!("local17.rs");
include!("domain.rs");
include!("block16.rs");
fn main(){
    let data=std::fs::read_to_string("r44_16.g6").unwrap();
    let sides:Vec<_>=data.lines().map(decode16).collect();
    order16(&sides)
}
