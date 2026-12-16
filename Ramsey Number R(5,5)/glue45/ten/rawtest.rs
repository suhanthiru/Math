#![allow(dead_code)]
include!("archive.rs");
fn main(){let c=census();assert_eq!(c.low.len(),108);assert_eq!(c.high.len(),3)}
