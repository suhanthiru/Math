/* Strict feasibility of a pair assignment. Each unordered pair is given
   one of three states. At each link edge, the incidents cannot both
   be missing, and cannot both be outgoing. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
constexpr U all=(U(1)<<63)-1;
constexpr U base=all/7;
int pop(U x){return __builtin_popcountll(x);}
int first(U x){assert(x);return __builtin_ctzll(x);}
struct Arc{int x,y,z;};
Arc triples[35];
int pairid[7][7];
struct Test{
    U ban[63];int order[21];
    U nodes=0,answer;
    void deny(int a,int b){ban[a]|=U(1)<<b;ban[b]|=U(1)<<a;}
    void corner(int i,int j,int k){
        int x=pairid[i][j]*3,y=pairid[i][k]*3;
        deny(x,y);
        deny(x+1+(i>j),y+1+(i>k));
    }
    bool dfs(U mask,U left){
        ++nodes;
        while(true){
            U a=mask&base,b=(mask>>1)&base,c=(mask>>2)&base;
            if((left&~(a|b|c)))return false;
            U forced=left&~((a&b)|(b&c)|(a&c));
            if(!forced){
                if(!left){answer=mask;return true;}
                U select=left&~(a&b&c);
                if(!select)select=left;
                for(int q:order)if((select>>q)&1){
                    U z=mask&(U(7)<<q),other=mask^z;
                    while(z){
                        U bit=U(1)<<first(z);
                        if(dfs((other|bit)&~ban[first(z)],left^(U(1)<<q)))return true;
                        z-=bit;
                    }
                    return false;
                }
                assert(false);
            }
            int q=first(forced);
            int w=first(mask&(U(7)<<q));
            mask&=~ban[w];
            left^=U(1)<<q;
        }
    }
    bool run(U h){
        fill(ban,ban+63,U(0));
        for(U x=h;x;x&=x-1){
            auto [a,b,c]=triples[first(x)];
            corner(a,b,c);corner(b,c,a);corner(c,a,b);
        }
        for(int q=0;q<21;++q)order[q]=3*q;
        sort(order,order+21,[&](int i,int j){return pop(ban[i])>pop(ban[j]);});
        bool res=dfs(all,base);
        if(res){
            assert(pop(answer)==21);
            for(U t=answer;t;t&=t-1)assert((answer&ban[first(t)])==0);
        }
        return res;
    }
};
int main(int argc,char**argv){
    int v=0;
    for(int j=1;j<7;++j)for(int i=0;i<j;++i)pairid[i][j]=pairid[j][i]=v++;
    int p=0;for(int k=2;k<7;++k)for(int j=1;j<k;++j)for(int i=0;i<j;++i)triples[p++]={i,j,k};
    assert(p==35);
    ifstream src("../../correia/hosts.txt");
    ofstream outfile("obstructions.tsv"),hist("orientable.bin",ios::binary);
    U h;string rest;
    Test test;
    array<U,36> yes{},no{},core{};
    int n=0,lower=argc>1?stoi(argv[1]):0;
    while(src>>h){
        getline(src,rest);int m=pop(h);
        if(m<lower)continue;
        bool can=test.run(h);
        hist.put(char(can));
        if(can)++yes[m];
        else{
            ++no[m];bool minimal=true;
            for(U x=h;x;x&=x-1)if(!test.run(h^(U(1)<<first(x)))){minimal=false;break;}
            if(minimal){++core[m];outfile<<h<<"\t"<<m<<"\n";}
        }
        if(++n%100000==0)cout<<n<<" tested, "<<test.nodes<<" nodes"<<endl;
    }
    cout<<"edges yes no minimal"<<endl;
    for(int e=0;e<=35;++e)if(yes[e]+no[e])cout<<e<<" "<<yes[e]<<" "<<no[e]<<" "<<core[e]<<endl;
    cout<<"total "<<n<<" nodes "<<test.nodes<<endl;
    if(!lower)assert(n==1295600);
}
