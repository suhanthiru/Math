#include "rich.hpp"
int main(int argc,char **argv){
    if(argc!=4){cerr<<"prepare number-of-twos m basename\n";return 2;}
    int r=atoi(argv[1]),m=atoi(argv[2]);
    ofstream a(string(argv[3])+".rows");
    a<<r<<" "<<m<<"\n";
    int nc=0,nd=0,half=0;
    for(auto &p:patterns())if(p.r==r&&p.C.e==m){
        a<<"C";
        for(int i=0;i<10;i++){
            int x=0;
            for(int j=0;j<10;j++)if(p.C.adj(p.order[i],p.order[j]))x|=1<<j;
            a<<" "<<x;
        }
        a<<"\n";nc++;
        int gap=Gram(p.C).allgap();
        half=gap/4;
        cout<<p.C.number<<" "<<p.C.degrees()<<" e="<<m<<" gap="<<gap<<" half="<<half<<endl;
    }
    for(auto &d:readD())if(d.e==10+m){
        int penalty=(1100-40*d.e+d.sum2-lower(90-2*m,11))/2;
        if(penalty>half)continue;
        a<<"D";for(int i=0;i<11;i++)a<<" "<<d.r[i];a<<"\n";nd++;
    }
    cout<<"C "<<nc<<" D "<<nd<<" pairs "<<nc*nd<<endl;
}
