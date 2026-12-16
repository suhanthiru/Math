#pragma once
#include "../base.hpp"
#include<thread>
#include<atomic>
constexpr u32 All=(1u<<24)-1;
struct Rec{
    u32 b[24]{},r[24]{};
    int edges=0;
    Rec(const string& s){
        for(int i=0;i<24;++i){
            for(int j=0;j<i;++j){
                int k=pairid(i,j);bool blue=(s[k/6+1]-63)>>(5-k%6)&1;
                auto g=blue?b:r;g[i]|=1u<<j;g[j]|=1u<<i;edges+=blue;
            }
        }
    }
    bool tri(u32 v)const{
        while(v){
            int i=take(v);u32 w=v&r[i];while(w){int j=take(w);if(r[j]&w)return true;}
        }
        return false;
    }
    bool four(u32 v)const{
        while(v){int i=take(v);if(tri(v&r[i]))return true;}
        return false;
    }
    template<typename Visit> void enumerate(Visit f)const{
        u32 a=All;
        auto ext=[&](auto&&go,int s,u32 base,u32 y,u32 x,int needed)->void{
            while(count1(x)>=needed){
                int q=take(x);
                if(tri(r[q]&y))continue;
                u32 both=y|base;
                if(count1(r[q]&both)>8||count1(b[q]&both)>8)continue;
                u32 z=y|(1u<<q);
                if(needed>1){go(go,s,base,z,x,needed-1);continue;}
                u32 p=base|z;
                bool ok=true;
                for(u32 t=p;t;){int d=count1(b[take(t)]&p);if(d<7||d>8){ok=false;break;}}
                if(ok&&!four(p))f(p);
            }
        };
        for(int k=0;k<=8;++k){
            int lowd=32,at=-1;
            for(u32 v=a;v;){int i=take(v);int d=count1(b[i]&a);if(d<lowd)at=i,lowd=d;}
            a^=1u<<at;
            if(lowd<7)continue;
            u32 bc=b[at]&a,rc=r[at]&a;
            auto choose=[&](auto&& self,u32 bset,u32 left,int desired)->void{
                if(count1(bset)==desired){
                    u32 base=bset|1u<<at;
                    if(four(bset))return;
                    u32 rest=0;
                    // Every red neighbour has at most three red contacts
                    // inside the red block (a triangle-free (3,4)-graph).
                    // Its total red degree is at least seven.
                    for(u32 x=rc;x;){
                        int i=take(x);
                        if(count1(bset&r[i])>=3&&!tri(bset&r[i]))rest|=1u<<i;
                    }
                    ext(ext,0,base,0,rest,15-desired);return;
                }
                while(count1(bset)+count1(left)>=desired){
                    int i=take(left);
                    if(count1(b[i]&bset)<=3)self(self,bset|(1u<<i),left,desired);
                }
            };
            if(count1(rc)>=8)choose(choose,0,bc,7);
            if(count1(rc)>=7&&lowd>=8)choose(choose,0,bc,8);
        }
    }
};

using Ord=array<u8,8>;
const Ord id8={0,1,2,3,4,5,6,7};
struct LGraph{
    u32 r[8]{};
    explicit LGraph(u32 word){
        for(int i=1;i<8;i++)for(int j=0;j<i;j++)if(word>>pairid(i,j)&1){
            r[i]|=1u<<j;r[j]|=1u<<i;
        }
    }
    LGraph(const Rec &g,const Ord &order){
        for(int i=0;i<8;i++)for(int j=0;j<8;j++)r[i]|=(g.r[order[i]]>>order[j]&1)<<j;
    }
    u32 encode(const Ord &p)const{
        u32 v=0;
        for(int i=1;i<8;i++)for(int j=0;j<i;j++)v|=(r[p[i]]>>p[j]&1)<<pairid(i,j);
        return v;
    }
    // An isomorphism preserves degree, the sum and the sum of squares of neighbour degrees
    array<int,8> labels() const{
        array<int,8>d{};
        for(int i=0;i<8;i++){
            d[i]=count1(r[i])*65536;
            for(u32 v=r[i];v;){
                int w=count1(r[take(v)]);d[i]+=w*512+w*w;
            }
        }
        return d;
    }
    template<class F>
    void generate(const Ord &start,const array<int,8> &d,F f)const{
        Ord p=start;
        auto dfs=[&](auto&&go,int i)->void{
            if(i==8){f(p,encode(p));return;}
            for(int j=i;j<8&&d[p[j]]==d[p[i]];j++){
                swap(p[i],p[j]);go(go,i+1);swap(p[i],p[j]);
            }
        };
        dfs(dfs,0);
    }
    auto canon()const{
        auto d=labels();Ord p=id8;
        sort(p.begin(),p.end(),[&](int i,int j){return d[i]<d[j];});
        pair<u32,Ord> result{~0u,{}};
        generate(p,d,[&](const Ord &z,u32 w){if(w<result.first)result={w,z};});
        return result;
    }
    vector<Ord> symmetries()const{
        vector<Ord> v;
        auto w=encode(id8);
        auto d=labels();
        assert(is_sorted(d.begin(),d.end()));
        generate(id8,d,[&](const Ord &z,u32 q){if(w==q)v.push_back(z);});
        return v;
    }
};
struct Mark{
    u32 row;
    Ord labels;
    int edges;
    bool operator<(const Mark& other)const{
        if(edges!=other.edges)return edges>other.edges;
        return tie(row,labels)<tie(other.row,other.labels);
    }
    u32 mask() const{u32 x=0;for(int i:labels)x|=1u<<i;return x;}
};
using Table=map<u32,vector<Mark>>;
vector<Rec> entries;
void readentries(){
    ifstream in("../../upper/r45_24.g6");string s;
    while(getline(in,s))entries.emplace_back(s);
    assert(entries.size()==352366);
}
Table read_table(){
    ifstream in("marks.bin",ios::binary);assert(in);
    u32 code=0,n=0;Table out;
    while(in.read((char*)&code,4)){
        in.read((char*)&n,4);
        auto &v=out[code];v.resize(n);in.read((char*)v.data(),n*sizeof(Mark));assert(in);
    }
    return out;
}
