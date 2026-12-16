#pragma once
#include "../base.hpp"
#include <thread>
#include <mutex>
#include <atomic>
#include <random>
#include <cmath>
constexpr u32 PALL=(1u<<17)-1;
using Labels=array<int,7>;
constexpr Labels ID={0,1,2,3,4,5,6};
struct Shape {
    int n=0,number=0;
    u32 r[7]{};
    vector<Labels> aut;
    bool adj(int i,int j) const{return (r[i]>>j)&1;}
    Shape(int h,u32 bits):n(h){
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(bits>>pairid(i,j)&1){
            r[i]|=1u<<j;r[j]|=1u<<i;
        }
    }
    u32 word(const Labels& p=ID)const{
        u32 v=0;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)v|=u32(adj(p[i],p[j]))<<pairid(i,j);
        return v;
    }
    bool clique(u32 set,bool red)const{
        while(set){
            int i=take(set);
            if((red?~r[i]:r[i])&set)return false;
        }
        return true;
    }
    bool ok() const{
        for(u32 s=0;s<bit(n);s++){
            if(count1(s)==4&&clique(s,false))return false;
            if(count1(s)==5&&clique(s,true))return false;
        }
        return true;
    }
    string degrees()const{
        string s;
        for(int i=0;i<n;i++)s+=char('0'+count1(r[i]));
        return s;
    }
    Labels ordering()const{
        // Expose red pairs and triangles early. Among tied choices
        // prefer vertices with small row domains.
        double best=1e100;Labels p=ID,out=p;
        do{
            double cost=0;double val=1;
            for(int i=0;i<n-1;i++){
                int t=p[i];int m=count1(r[t]);
                int red=0,rt=0,bt=0;
                for(int j=0;j<i;j++){
                    int v=p[j];
                    red+=adj(t,v);
                    for(int k=0;k<j;k++)if(adj(t,v)==adj(t,p[k])&&adj(t,v)==adj(v,p[k])){
                        (adj(t,v)?rt:bt)++;
                    }
                }
                // Rough estimate of the compatible domain. Only affects search order.
                val*= (m+n-6>=5?900.0:5100.0) * pow(.04,red) * pow(.75,i-red) * pow(.32,rt) * pow(.7,bt);
                cost+=val;
            }
            if(cost<best){best=cost;out=p;}
        }while(next_permutation(p.begin(),p.begin()+n));
        return out;
    }
};
vector<Shape> shapes(int n){
    vector<Shape> out;vector<u8> marked(bit(n*(n-1)/2));int i=0;
    for(u32 code=0;code<marked.size();code++)if(!marked[code]){
        Shape g(n,code);Labels p=ID;
        do{
            u32 id=g.word(p);marked[id]=1;
            if(id==code)g.aut.push_back(p);
        }while(next_permutation(p.begin(),p.begin()+n));
        if(g.ok()){g.number=++i;out.emplace_back(move(g));}
    }
    return out;
}
constexpr int NROWS=7991;
constexpr int W=(NROWS+63)/64;
using Bits=array<u64,W>;
struct Paley{
    u32 b[17]{},r[17]{};
    bool b2[1<<17]{},r2[1<<17]{},b3[1<<17]{},r3[1<<17]{};
    int id[1<<17];
    vector<u32> rows;
    vector<array<u16,136>> orbit;
    bool primary[NROWS]{};
    int end[9]{};
    vector<Bits> ok[2];
    int words;
    bool edge(u32 *g,u32 x)const{
        while(x){int i=take(x);if(g[i]&x)return true;}
        return false;
    }
    bool triangle(u32 *g,u32 x)const{
        while(x){int i=take(x);if(edge(g,g[i]&x))return true;}
        return false;
    }
    void init(){
        for(int i=0;i<17;i++){
            for(int j=1;j<=8;j++)b[i]|=1u<<((i+j*j)%17);
            r[i]=PALL^b[i]^(1u<<i);
        }
        for(u32 x=0;x<=PALL;x++){
            b2[x]=edge(b,x);r2[x]=edge(r,x);b3[x]=triangle(b,x);r3[x]=triangle(r,x);
            id[x]=-1;
        }
        for(int t=8;t>=0;t--){
            for(u32 x=0;x<=PALL;x++)if(count1(x)==t&&!b3[x]){
                id[x]=int(rows.size());rows.push_back(x);
            }
            end[t]=int(rows.size());
        }
        assert(rows.size()==NROWS);
        orbit.resize(rows.size());
        for(int i=0;i<int(rows.size());i++){
            int at=0;primary[i]=true;
            for(int a=1;a<=8;a++)for(int c=0;c<17;c++){
                u32 y=0;
                for(u32 x=rows[i];x;)y|=1u<<((a*a*take(x)+c)%17);
                assert(id[y]>=0);
                orbit[i][at++]=u16(id[y]);
                if(id[y]<i)primary[i]=false;
            }
        }
        for(auto &v:ok)v.resize(rows.size());
        for(int i=0;i<int(rows.size());i++)for(int j=0;j<int(rows.size());j++){
            u32 s=rows[i],t=rows[j];
            if(!b2[s&t])ok[0][i][j/64]|=bit(j%64);
            if(!r3[PALL^(s|t)])ok[1][i][j/64]|=bit(j%64);
        }
    }
};
inline Paley P;
