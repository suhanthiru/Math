#include "../regular/star.hpp"
vector<Part> smalls(int size){
    ifstream f(size==10?"r44_10.g6":"../regular/r44_11.g6");
    assert(f);string s;
    vector<Part> ds;
    while(getline(f,s)){
        Part g;g.n=size;g.number=int(ds.size());
        for(int i=0;i<size;i++)for(int j=0;j<i;j++){
            int x=pairid(i,j);
            if(((s[1+x/6]-63)>>(5-x%6))&1)g.r[i]|=1<<j,g.r[j]|=1<<i;
        }
        g.analyze();ds.push_back(g);
    }
    return ds;
}
int main(){
    for(int n:{10,11}){
        auto d=smalls(n);
        for(int m=15;m<=20;m++){
            int e=5*(n-9)+m;
            map<int,int> h;int md=100;
            for(auto &g:d)if(g.e==e){h[g.triangles()]++;md=min(md,g.triangles(false));}
            cout<<"n "<<n<<" m "<<m<<" min blue "<<md<<" T ";
            for(auto [x,y]:h)cout<<x<<":"<<y<<" ";
            cout<<endl;
        }
    }
}
