#pragma once
#include "links.hpp"
#include <functional>
#include <mutex>
#include <random>
struct Restriction{
    u32 vertices;
    u8 cap;bool red;
    int val(const Rec &g,const Mark &mk,const Ord &per,u32 privateMask)const{
        u32 m=privateMask;
        for(u32 x=vertices;x;){
            int j=mk.labels[per[take(x)]];
            m&=(red?g.r:g.b)[j];
        }
        return count1(m);
    }
};
struct Conditions:LGraph{
    vector<Restriction> tests;
    vector<Ord> orientations;
    explicit Conditions(u32 w):LGraph(w),orientations(symmetries()){
        for(int i=0;i<8;i++)tests.push_back({1u<<i,u8(24-count1(r[i])),true});
        for(int i=1;i<8;i++)for(int j=0;j<i;j++){
            bool red=r[i]>>j&1;
            u32 z=(1u<<i)|(1u<<j);
            int c=red?13-count1(r[i]&r[j]):11-count1(255&~(r[i]|r[j]|z));
            tests.push_back({z,u8(c),red});
        }
        for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(r[i]>>j&1){
            for(u32 t=r[i]&r[j]&u32(low(j));t;){
                int k=take(t);int c=4-count1(r[k]&r[j]&r[i]);
                tests.push_back({(1u<<i)|(1u<<j)|(1u<<k),u8(c),true});
            }
        }
        assert(tests.size()<=64);
    }
    vector<int> move(const Ord&p)const{
        vector<int> result;
        for(auto a:tests){
            u32 z=0;for(u32 x=a.vertices;x;)z|=1u<<p[take(x)];
            int i=0;
            for(auto b:tests){
                if(b.vertices==z){assert(b.cap==a.cap);break;}
                i++;
            }
            assert(i<int(tests.size()));
            result.push_back(i);
        }
        return result;
    }
};
struct Data{
    array<u8,64> a{};
    Data(const Mark &m,const Conditions &conds){
        const Rec &g=entries[m.row];
        u32 p=All^m.mask();int i=0;
        for(auto &q:conds.tests)a[i++]=u8(q.val(g,m,id8,p));
    }
};
struct Summary{
    int type;u32 id;
    const vector<Mark> &marks;int n;
    Conditions f;
    vector<Data> rows;
    vector<int> order;
    int minv[64],maxv[64];int limit=242;
    bool dead=false;
    Summary(int i,u32 w,const vector<Mark> &ms,int lim=242):type(i),id(w),marks(ms),n(int(ms.size())),f(w),limit(lim){
        if(marks[0].edges*2<limit){n=0;dead=true;return;}
        while(marks[0].edges+marks[n-1].edges<limit)--n;
        rows.reserve(n);for(int k=0;k<n;k++)rows.emplace_back(ms[k],f);
        int d=int(f.tests.size());
        vector<pair<u64,int>> scores;
        for(int j=0;j<d;j++){
            int freq[17]={};minv[j]=17;maxv[j]=0;
            for(int k=0;k<n;k++){
                int x=rows[k].a[j];
                freq[x]++;minv[j]=min(minv[j],x);maxv[j]=max(maxv[j],x);
            }
            int cap=f.tests[j].cap;
            u64 fail=0;
            for(int x=0;x<=16;x++)for(int y=0;y<=16;y++)if(x+y>cap)fail+=u64(freq[x])*freq[y];
            scores.emplace_back(~fail,j);
        }
        sort(scores.begin(),scores.end());for(auto [v,j]:scores)order.push_back(j);
    }
    vector<int> compatible_order(const vector<int> &per)const{
        vector<int> v;
        for(int a:order)if(maxv[a]+maxv[per[a]]>f.tests[a].cap)v.push_back(a);
        return v;
    }
    template<class Hit>
    void enumerate(Hit &&hit,int step=1)const{
        if(dead)return;
        int words=(n+63)/64;
        vector<int> off(order.size(),0);
        int count=0;
        for(int j:order){
            off[j]=count;
            count+=maxv[j]-minv[j];
        }
        vector<u64> by(u64(words)*count);
        for(int j:order){
            if(minv[j]==maxv[j])continue;
            for(int k=0;k<n;k++){
                int h=rows[k].a[j]-minv[j];
                if(h+minv[j]<maxv[j])by[(off[j]+h)*words+k/64]|=bit(k%64);
            }
            for(int h=1;h<maxv[j]-minv[j];h++){
                auto z=by.data()+(off[j]+h)*words;
                for(int k=0;k<words;k++)z[k]|=z[k-words];
            }
        }
        for(int p=0;p<int(f.orientations.size());p++){
            auto perm=f.move(f.orientations[p]);
            vector<int> idx=compatible_order(perm);
            bool impossible=false;
            for(int j:idx)if(minv[j]+minv[perm[j]]>f.tests[j].cap){impossible=true;break;}
            if(impossible)continue;
            int right=n;
            for(int i=0;i<n;i+=step){
                while(right>i&&marks[i].edges+marks[right-1].edges<limit)--right;
                if(right<=i)break;
                const u64 *keep[64];int t=0;bool bad=false;
                for(int j:idx){
                    int b=perm[j];
                    int cap=f.tests[j].cap-rows[i].a[j];
                    if(cap<minv[b]){bad=true;break;}
                    if(cap<maxv[b])keep[t++]=by.data()+(off[b]+cap-minv[b])*words;
                }
                if(bad)continue;
                int first=i/64,last=(right-1)/64;
                for(int k=first;k<=last;k++){
                    u64 x=~u64(0);
                    if(k==first)x<<=i%64;
                    if(k==last&&right%64)x&=low(right%64);
                    for(int z=0;z<t&&x;z++)x&=keep[z][k];
                    if(x)hit(i,p,k*64,x);
                }
            }
        }
    }
};
template<class Func> void process(Table &groups,int nthreads,Func &&run,int start=1,int end=100000){
    vector<thread> pool;
    vector<pair<u32,const vector<Mark>*>> todo;
    vector<int> rank;
    for(auto &[c,v]:groups){
        todo.emplace_back(c,&v);
        int i=int(todo.size());
        if(i>=start&&i<=end)rank.push_back(i);
    }
    sort(rank.begin(),rank.end(),[&](int i,int j){return todo[i-1].second->size()>todo[j-1].second->size();});
    atomic<int> index{0};
    for(int k=0;k<nthreads;k++)pool.emplace_back([&,k]{
        for(;;){
            int q=index.fetch_add(1);
            if(q>=int(rank.size()))break;
            int i=rank[q];auto [w,ms]=todo[i-1];
            run(i,w,*ms,k);
        }
    });
    for(auto &t:pool)t.join();
}
