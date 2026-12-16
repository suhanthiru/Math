include!("anchor.rs");
include!("weighted.rs");
include!("support.rs");
fn main(){
    let stars=read_stars();
    let rules=[
        Rule{price:2,penalty:0,cap:grams("dual1.cert",&stars,2,0)},
        Rule{price:4,penalty:1,cap:grams("rate4.cert",&stars,4,1)},
        Rule{price:5,penalty:1,cap:grams("rate5.cert",&stars,5,1)},
    ];
    let overlap=all_contacts(&stars);
    certify("support.cert",&stars,&overlap,&rules,14,16,true,true);
}
