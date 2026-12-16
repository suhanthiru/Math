#pragma once
#include "p17.hpp"
// Side B has order 17 and A has order 16. Contacts are blue masks in L order.
using Tuples=array<u32,7>;
constexpr u32 ALL16=65535;
struct Graph16{
    array<u32,16> red{},blue{};
    vector<array<u32,16>> group;
    void rec(array<u32,16> &q,int i,u32 avail){
        if(i==16){group.push_back(q);return;}
        u32 candidates=avail;
        for(int j=0;j<i;j++)candidates&=(red[i]>>j)&1?red[q[j]]:blue[q[j]];
        while(candidates){
            int a=take(candidates);
            if(count1(red[i])!=count1(red[a]))continue;
            q[i]=a;rec(q,i+1,avail^(1<<a));
        }
    }
    explicit Graph16(const string& s){
        assert(s.size()==21&&s[0]=='O');
        for(int j=0;j<16;j++)for(int i=0;i<j;i++){
            int w=pairid(i,j);auto &v=(((s[1+w/6]-63)>>(5-w%6))&1)?blue:red;
            v[i]|=1u<<j;v[j]|=1u<<i;
        }
        array<u32,16> q{};rec(q,0,ALL16);assert(group.size()==8);
    }
    u32 move(u32 v,int k)const{
        u32 image=0;for(;v;)image|=1u<<group[k][take(v)];return image;
    }
};
vector<Graph16> sixteen(){
    ifstream f("r44_16.g6");assert(f);vector<Graph16> out;
    string s;while(f>>s)out.emplace_back(s);
    assert(out.size()==2);return out;
}
vector<Tuples> read17(string file){
    ifstream f(file);assert(f);vector<Tuples> t;Tuples a;
    while(f>>a[0]){
        for(int k=1;k<7;k++)f>>a[k];
        assert(f);t.push_back(a);
    }
    assert(f.eof()&&!t.empty());return t;
}
struct Filter{
    static constexpr int WIDTH=90;
    u64 a[WIDTH]{};
    void put(int i){a[i>>6]|=bit(i&63);}
    void meet(const Filter&f){for(int k=0;k<WIDTH;k++)a[k]&=f.a[k];}
    void exclude(const Filter&f){for(int k=0;k<WIDTH;k++)a[k]&=~f.a[k];}
    void combine(const Filter& f,const Filter& g){for(int k=0;k<WIDTH;k++)a[k]=f.a[k]&g.a[k];}
    int count()const{int n=0;for(auto v:a)n+=count1(v);return n;}
};
struct Lists{
    Graph16 p;
    vector<u32> rows;
    vector<int> id;
    vector<array<u16,8>> images;
    Filter minweight[9],contains[16],root;
    vector<Filter> red[9],blue,third[5];
    vector<u8> r2,r3,b2,b3;
    Lists(const Graph16& a):p(a),id(65536,-1),r2(65536),r3(65536),b2(65536),b3(65536){
        int h=0;
        for(u32 v=0;v<=ALL16;v++){
            if(v!=0){
                u32 w=v;int i=take(w);
                r2[v]=r2[w]||bool(w&a.red[i]);b2[v]=b2[w]||bool(w&a.blue[i]);
                r3[v]=r3[w]||r2[w&a.red[i]];b3[v]=b3[w]||b2[w&a.blue[i]];
            }
            if(!b3[v]){
                int j=int(rows.size());assert(j<Filter::WIDTH*64);rows.push_back(v);
                int d=count1(v);assert(d<=8);
                for(int k=0;k<=d;k++)minweight[k].put(j);
                for(u32 u=v;u;)contains[take(u)].put(j);
                array<u16,8> transform{};bool least=true;
                for(int k=0;k<8;k++){transform[k]=a.move(v,k);if(transform[k]<v)least=false;}
                if(least)root.put(j);images.push_back(transform);
            }
            if(!r3[v])id[v]=h++;
        }
        int n=int(rows.size());blue.resize(n);for(auto& r:red)r.resize(n);
        for(auto& r:third)r.resize(h);
        for(int i=0;i<n;i++){
            u32 v=rows[i];
            for(int j=0;j<n;j++){
                if(!b2[v&rows[j]])blue[i].put(j);
                u32 t=ALL16&~(v|rows[j]);
                if(!r3[t])red[count1(t)][i].put(j);
            }
            for(int l=1;l<=8;l++)for(int k=0;k<Filter::WIDTH;k++)red[l][i].a[k]|=red[l-1][i].a[k];
        }
        for(u32 v=0;v<=ALL16;v++)if(id[v]>=0){
            int i=id[v];for(int j=0;j<n;j++){
                u32 t=v&~rows[j];
                if(!r2[t])third[count1(t)][i].put(j);
            }
            for(int l=1;l<=4;l++)for(int k=0;k<Filter::WIDTH;k++)third[l][i].a[k]|=third[l-1][i].a[k];
        }
    }
};
struct Walk16{
    const Lists& t;
    const Shape& g;
    const Tuples& b;
    Tuples a{};
    u64 cap,num=0,calls=0;
    int root=0,upper=7*24-2,limit[128]{};
    Filter pool[8][7];
    int counts[8][7]{};
    vector<Tuples> output;
    Walk16(const Lists& t,const Shape& g,const Tuples& b,u64 cap):t(t),g(g),b(b),cap(cap){}
    bool minimal(){
        for(int h=0;h<8;h++){
            if(t.p.move(a[root],h)!=a[root])continue;
            for(int j=0;j<7;j++){
                u32 y=t.p.move(a[j],h);if(y<a[j])return false;
                if(y>a[j])break;
            }
        }return true;
    }
    void start(){
        for(u32 s=1;s<128;s++){
            int k=count1(s);if(k>3||!g.clique(s,true))continue;
            u32 l=127,missing=PALL;for(u32 v=s;v;){
                int i=take(v);l&=g.r[i];missing&=~b[i];
            }
            int d=(k==1?24:k==2?13:4)-count1(l)-count1(missing);
            if(d<0)return;
            limit[s]=min(d,k==3?4:k==2?8:16);
        }
        for(int j=0;j<7;j++){
            if(count1(g.r[j])>=count1(g.r[root]))root=j;
            int lo=16-limit[1<<j];if(lo>8)return;
            pool[0][j]=t.minweight[lo];
            upper-=count1(g.r[j])+17-count1(b[j]);
        }
        pool[0][root].meet(t.root);
        for(int j=0;j<7;j++){counts[0][j]=pool[0][j].count();if(!counts[0][j])return;}
        dfs(0,127,0);
    }
    void dfs(int depth,u32 todo,int charge){
        calls++;
        if(!todo){
            if(minimal()){num++;output.push_back(a);}
            return;
        }
        int i=-1,score=999999;
        for(u32 f=todo;f;){int j=take(f);int val=counts[depth][j]*8-count1(g.r[j]);
            if(val<score)i=j,score=val;
        }
        u32 rest=todo^(1<<i),earlier=127^todo;
        auto &source=pool[depth][i];
        for(int w=0;w<Filter::WIDTH;w++){
            for(u64 z=source.a[w];z;){
                int q=64*w+take(z);a[i]=t.rows[q];
                int cost=charge+16-count1(a[i]);
                if(cost+8*count1(rest)>upper)continue;
                bool ok=true;
                for(u32 f=rest;f;){
                    int j=take(f);auto &dest=pool[depth+1][j];
                    bool red=g.adj(i,j);u32 both=u32(bit(i)|bit(j));
                    dest.combine(pool[depth][j],red?t.red[limit[both]][q]:t.blue[q]);
                    if(red){
                        for(u32 v=earlier&g.r[i]&g.r[j];v;){
                            int k=take(v);int ix=t.id[ALL16&~(a[i]|a[k])];assert(ix>=0);
                            dest.meet(t.third[limit[both|bit(k)]][ix]);
                        }
                    }else{
                        u32 forbid=0;
                        for(u32 v=earlier&~(g.r[i]|g.r[j]);v;)forbid|=a[i]&a[take(v)];
                        for(;forbid;)dest.exclude(t.contains[take(forbid)]);
                    }
                    if(!(counts[depth+1][j]=dest.count())){ok=false;break;}
                }
                if(!ok)continue;
                dfs(depth+1,rest,cost);
                if(cap&&num>=cap)return;
            }
        }
    }
};
