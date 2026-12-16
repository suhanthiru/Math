// Enumeration of marked (4,5,24) links in order-45 minimum-codegree branch
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using u64=uint64_t;using u32=uint32_t;using u16=uint16_t;using u8=uint8_t;
using Perm=array<int,7>;
constexpr u64 bit(int i){return 1ull<<i;}
constexpr u64 low(int i){return bit(i)-1;}
template<class I> inline int count1(I i){return popcount((u64)i);}
template<class I> inline int take(I& s){int i=countr_zero((u64)s);s&=s-1;return i;}
using clock0=chrono::steady_clock;
const auto started=clock0::now();
double seconds(){return chrono::duration<double>(clock0::now()-started).count();}
struct Entry{int line,edges,L,type;};
// Graph made from catalogue with first 7 = L then next 17 = private side.
// Bit i in red[j] is true iff ij is a red edge. Red = complement of graph6.
struct Link {
    int index,edges;
    u32 red[24]{};
    u32 color(int i,bool r)const{return r?red[i]:red[i]^0xffffffu^(1u<<i);}
    u32 cross(int i,bool r)const{return color(i,r)>>7;}
};
int pairid(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
struct Family {
    string name;u32 red[7]{};
    vector<Perm> aut;
    map<u32,Perm> maps;
    vector<Link> links;
    int deg[7]; // blue
    int rem[21]; // possible own-color common vertices in A+B
    void init(string s){
        name=s;
        for(int i=0;i<7;i++){
            for(int j=0;j<7;j++)red[i]|=u32(s[i*8+j]-'0')<<j;
            deg[i]=6-count1(red[i]);
        }
        for(int i=0;i<7;i++)for(int j=0;j<i;j++){
            bool r=red[i]>>j&1;
            rem[pairid(i,j)]=13-(r?0:2)-count1((r?(red[i]&red[j]):(~(red[i]|red[j]|bit(i)|bit(j))))&127);
        }
        Perm p={0,1,2,3,4,5,6};
        do{
            u32 v=0; bool good=true;
            for(int i=1;i<7;i++)for(int j=0;j<i;j++)if(red[i]>>j&1){
                v|=1u<<pairid(p[i],p[j]);
                good&=bool(red[p[i]]>>p[j]&1);
            }
            maps.emplace(v,p);
            if(good)aut.push_back(p);
        }while(next_permutation(p.begin(),p.end()));
    }
};
Family fam[24];
vector<string> catalogue;
vector<Entry> dataIndex;
Link aligned(int index,const Perm &p){ // p maps canonical labels to alternative canonical labels
    auto [line,edges,mask,type]=dataIndex[index];
    auto &s=catalogue.at(line);
    int in[7],outside[17],m=0,n=0;
    auto red=[&](int i,int j){int k=pairid(i,j);return 1-(((s[1+k/6]-63)>>(5-k%6))&1);};
    for(int i=0;i<24;i++)if(mask>>i&1)in[m++]=i;else outside[n++]=i;
    assert(m==7&&n==17);
    u32 v=0;
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)if(red(in[i],in[j]))v|=1u<<pairid(i,j);
    const Perm &a=fam[type].maps.at(v);
    int labels[24];
    for(int i=0;i<7;i++)labels[i]=in[a[p[i]]];
    for(int i=0;i<17;i++)labels[i+7]=outside[i];
    Link l;l.index=index;l.edges=edges;
    int e=0;
    for(int i=0;i<24;i++)for(int j=0;j<i;j++)if(red(labels[i],labels[j])){
        l.red[i]|=1u<<j;l.red[j]|=1u<<i;
    }else e++;
    assert(e==edges);
    for(int i=0;i<7;i++)assert((l.red[i]&127)==fam[type].red[i]);
    return l;
}
constexpr Perm idperm={0,1,2,3,4,5,6};
void load(){
    ifstream shape("../upper/shapes.csv"),db("../upper/r45_24.g6");string s;
    map<string,int> names;getline(shape,s);int t=0;
    while(getline(shape,s)){
        s=s.substr(0,s.find(','));
        assert(s.size()==55);names[s]=++t;fam[t].init(s);
    }
    assert(t==23);
    while(getline(db,s))catalogue.push_back(s);
    assert(catalogue.size()==352366);
    for(auto file:{"../upper/subsets.csv","../upper/partners.csv"}){
        ifstream f(file);
        getline(f,s);
        while(getline(f,s)){
            replace(s.begin(),s.end(),',',' ');istringstream ss(s);Entry a;string key;
            ss>>a.line>>a.edges>>hex>>a.L>>key;a.type=names.at(key);
            int idx=int(dataIndex.size());dataIndex.push_back(a);
            if(a.edges>=119)fam[a.type].links.push_back(aligned(idx,idperm));
        }
    }
    assert(dataIndex.size()==192581);
    for(auto &f:fam)sort(f.links.begin(),f.links.end(),[](auto &a,auto &b){
        return a.edges!=b.edges?a.edges>b.edges:a.index<b.index;
    });
}
// Triangle bound t applies to common neighbors of a red L-triangle.
// A blue triangle in L has no blue contacts in either private side.
struct Profile{
    uint64_t cost=0,co=0;
    int e,index;
    array<u8,7> deficit{};
    array<u8,21> shared{};
    void init(const Link &a,const Perm &p=idperm){
        e=a.edges;index=a.index;cost=0;
        for(int i=0;i<7;i++){
            int f=8-count1(a.cross(p[i],0));assert(f>=0&&f<=8);
            cost|=u64(f)<<(i*5);deficit[i]=u8(f);
            for(int j=0;j<i;j++){
                bool r=a.red[p[i]]>>p[j]&1;
                int v=count1(a.cross(p[i],r)&a.cross(p[j],r));
                shared[pairid(i,j)]=u8(v);
            }
        }
    }
};
struct Instance{
    int t,a,b,k;
};
inline ostream& operator<<(ostream &os, const Instance &in){return os<<in.t<<" "<<in.a<<" "<<in.b<<" "<<in.k;}
inline istream& operator>>(istream &is, Instance &in){return is>>in.t>>in.a>>in.b>>in.k;}
// A total at least 248 and a one-sided ceiling of 129 imply both link sizes >=119.
template<class Func>
void enumerate(int t,Func callback,int threshold=250){
    auto &f=fam[t];
    vector<Profile> src(f.links.size()),dst(f.links.size());
    uint64_t cap=0,high=0;
    for(int i=0;i<7;i++){
        cap|=u64(16+f.deg[i])<<(i*5);
        high|=u64(16)<<(i*5);
    }
    vector<int> order(21);iota(order.begin(),order.end(),0);
    sort(order.begin(),order.end(),[&](int a,int b){return f.rem[a]<f.rem[b];});
    for(size_t i=0;i<src.size();i++)src[i].init(f.links[i]);
    for(int k=0;k<int(f.aut.size());k++){
        const Perm &p=f.aut[k];
        for(size_t i=0;i<src.size();i++)dst[i].init(f.links[i],p);
        for(size_t i=0;i<src.size()&&src[i].e*2>=threshold;i++){
            auto &a=src[i];
            auto limit=cap-a.cost;
            for(size_t j=i;j<dst.size() && a.e+dst[j].e>=threshold;j++){
                auto &b=dst[j];
                if(((limit-b.cost)&high)!=high)continue;
                bool ok=true;
                for(int h:order)if(a.shared[h]+b.shared[h]>f.rem[h]){ok=false;break;}
                if(ok)callback(Instance{t,a.index,b.index,k},f.links[i],f.links[j],p);
            }
        }
    }
}
