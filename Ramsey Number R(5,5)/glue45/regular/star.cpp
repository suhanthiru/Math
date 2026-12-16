#include "star.hpp"
int main(){
    auto C=readC();auto D=readD();
    ofstream f("survive.txt");
    for(auto &items:{&C,&D}){
        struct Row{int base=0,a=0,b=0,c=0,lo[5]{},sing=0;};
        map<int,Row> out;
        for(auto &p:*items){
            auto &row=out[p.e];
            row.base++;Gram q(p);
            int gap=q.allgap();if(gap<0)continue;row.a++;
            if(!q.psd())continue;
            row.b++;
            bool singular=false;
            for(int i=0;i<p.n;i++)if(q.R[i][i]<1e-4)singular=true;
            row.sing+=singular;
            int nc=0;
            auto test=[&](int gap,const Probe& v){
                nc+=gap==0;return gap>=0;
            };
            if(!q.shortvectors(8.19,test))continue;
            row.c++;row.lo[min(4,p.md)]++;
            f<<p.n<<" "<<p.number<<" "<<p.e<<" "<<p.degrees()<<" "<<gap<<" "<<nc<<" "<<p.triangles(false)<<"\n";
        }
        cout<<"e initial all PSD integral md1 md2 md3 md4 singular\n";
        for(auto &[e,s]:out)if(s.b)cout<<e<<" "<<s.base<<" "<<s.a<<" "<<s.b<<" "<<s.c<<" "<<s.lo[1]<<" "<<s.lo[2]<<" "<<s.lo[3]<<" "<<s.lo[4]<<" "<<s.sing<<endl;
        cout<<seconds()<<endl;
    }
}
