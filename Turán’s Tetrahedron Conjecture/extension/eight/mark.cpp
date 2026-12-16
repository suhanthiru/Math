/* Small dictionary for the six-root, one coloured vertex. */
#include <cstdint>
#include <array>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <cassert>
using namespace std;
using U=uint32_t;
constexpr U M=1<<20;
struct Data {U root,labels;};
static_assert(sizeof(Data)==8);
Data tbl[M];
int main(){
    int b[6][6][6]={},n=0;
    for(int k=2;k<6;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
        b[i][j][k]=b[i][k][j]=b[j][i][k]=b[j][k][i]=b[k][i][j]=b[k][j][i]=n++;
    }
    int nr=0;
    for(U root=0;root<M;root++)if(!tbl[root].labels){
        array<int,6> p={0,1,2,3,4,5};
        ++nr;
        do{
            U g=0,t=0;
            for(int k=2;k<6;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)
                g|=((root>>b[p[i]][p[j]][p[k]])&1)<<t++;
            assert(t==20&&root<=g);
            auto &v=tbl[g];
            if(v.labels==0)v={root,(1u<<19)-1};
            assert(v.root==root);
            for(int i=0;i<6;i++){
                int a=(v.labels>>(3*i))&7;
                v.labels-=U(max(0,a-p[i]))<<(3*i);
            }
        }while(next_permutation(p.begin(),p.end()));
    }
    for(auto v:tbl)assert(v.labels>0);
    assert(nr==2136);
    ofstream f("mark.bin",ios::binary);
    f.write(reinterpret_cast<const char*>(tbl),sizeof(tbl));f.close();assert(f);
    cout<<nr<<" roots"<<endl;
}
