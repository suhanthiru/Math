#include "base.hpp"
int main(){
    load();cerr<<seconds()<<" loaded\n";
    ofstream out("pairs.txt");
    for(int t=1;t<=23;t++){
        u64 n=0,h[260]={};
        enumerate(t,[&](Instance c,const Link &a,const Link &b,const Perm &p){
            n++;h[a.edges+b.edges]++;
            if(n<=3000000)out<<c<<"\n";
        });
        cout<<t<<" "<<fam[t].links.size()<<" "<<fam[t].aut.size()<<" "<<n;
        for(int e=250;e<=258;e++)cout<<" "<<h[e];
        cout<<" "<<seconds()<<endl;
    }
}
