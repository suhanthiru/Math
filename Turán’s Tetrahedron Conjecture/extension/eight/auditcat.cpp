// Standalone catalogue verifier, using a different coordinate system.
// Two orientation rows on a fixed missing graph cannot have intersecting
// orbits. It suffices to look at permutations preserving this graph.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint64_t;
using W=uint32_t;
using P=array<int,8>;
struct Action{
    W map[4][128];
    W operator()(W u)const {
        return map[0][u&127]|map[1][(u>>7)&127]|map[2][(u>>14)&127]|map[3][u>>21];
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    static_assert(endian::native==endian::little);
    int lo=stoi(argv[1]),hi=stoi(argv[2]);assert(0<=lo&&lo<=hi&&hi<=7);
    ifstream input(argv[3],ios::binary);assert(input);
    set<W> patterns;
    vector<Action> act;
    int position[8][8]={},full[8][8]={};
    for(int i=0,t=0;i<8;i++)for(int j=0;j<i;j++)full[i][j]=full[j][i]=t++;
    vector<bool> seen;
    W current=~W(0);
    U total=0,mass=0;
    int d=0;
    auto at=[](U r,int i,int j){return (r>>(8*i+j))&1;};
    while(true){
        U r;W count;
        input.read(reinterpret_cast<char*>(&r),8);
        if(!input){assert(input.eof()&&input.gcount()==0);break;}
        input.read(reinterpret_cast<char*>(&count),4);assert(input);
        W q=0,w=0;
        for(int i=0,n=0;i<8;i++){
            assert(!at(r,i,i));
            for(int j=i+1;j<8;j++){
                U s=at(r,i,j)+at(r,j,i);assert(s<=1);
                if(s==0)q|=1U<<full[i][j];
                else w|=W(at(r,i,j))<<n++;
            }
        }
        if(q!=current){
            current=q;assert(!patterns.count(q)&&popcount(q)>=lo&&popcount(q)<=hi);
            d=0;
            for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(!((q>>full[i][j])&1))
                position[i][j]=position[j][i]=d++;
            seen.assign(1U<<d,false);act.clear();
            P p{7,6,5,4,3,2,1,0};
            do{
                W s=0;
                for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(q>>full[p[i]][p[j]]&1)s|=1U<<full[i][j];
                patterns.insert(s);
                if(s!=q)continue;
                act.emplace_back();
                Action&a=act.back();
                W acc[28][2]={};
                for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(!(q>>full[i][j]&1))
                    acc[position[p[i]][p[j]]][p[i]<p[j]]=1U<<position[i][j];
                for(int c=0;c<4;c++)for(int y=0;y<128;y++){
                    W z=0;
                    for(int t=0;t<7;t++)z|=acc[7*c+t][y>>t&1];
                    a.map[c][y]=z;
                }
            }while(prev_permutation(p.begin(),p.end()));
        }
        assert(!seen[w]);
        int stab=0;
        for(auto&a:act){
            W z=a(w);seen[z]=true;stab+=z==w;
        }
        assert(stab>0&&U(stab)*count==40320);
        total++;mass+=count;
    }
    U goal=0,bin=1;
    for(int k=0;k<=hi;k++){
        if(k>=lo)goal+=bin<<(28-k);
        bin=bin*(28-k)/(k+1);
    }
    assert(mass==goal);
    cout<<"INDEPENDENT TOTAL "<<total<<" MASS "<<mass<<endl;
}
