#include "p17.hpp"
using A=array<int,4>;
int main(){
    P.init();ifstream f("all_triangles.txt");
    vector<A> all;
    int a,b,c,w,u;
    using T=array<int,5>;
    map<T,int> shapes;map<A,int> lab;
    vector<T> count;
    u64 total=0,unord=0;
    auto canon=[](A x,int m){
        if(m)sort(x.begin(),x.end());
        for(int k=0;k<136;k++){
            auto z=x;
            for(int j=0;j<4;j++)z[j]=P.orbit[x[j]][k];
            if(m)sort(z.begin(),z.end());
            if(z<x)return false;
        }
        return true;
    };
    ofstream out("quad.txt");
    while(f>>a>>b>>c>>w>>u){
        A v={P.id[a],P.id[b],P.id[c],0};
        for(int pos=0;pos<W;pos++)
           for(u64 cand=P.ok[1][v[0]][pos]&P.ok[1][v[1]][pos]&P.ok[1][v[2]][pos];cand;){
            int k=64*pos+take(cand);
            int d=P.rows[k];if(w&~d)continue;
            if(P.r2[PALL^(d|a|b)]||P.r2[PALL^(d|a|c)]||P.r2[PALL^(d|b|c)])continue;
            v[3]=k;if(!canon(v,0))continue;
            total++;
            bool minimal=u&&v[2]<=v[3]&&canon(v,1);
            unord+=minimal;
            A p{count1(a),count1(b),count1(c),count1(d)};sort(p.begin(),p.end());lab[p]++;
            out<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<minimal<<"\n";
        }
    }
    cout<<"Complete quadruples "<<total<<" unordered "<<unord<<endl;
    for(auto&[q,n]:lab)cout<<q[0]<<" "<<q[1]<<" "<<q[2]<<" "<<q[3]<<" "<<n<<endl;
}
