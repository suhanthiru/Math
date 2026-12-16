#pragma once
#include "base.hpp"
// Part of a red neighbourhood. The first m vertices are ordered shared
// neighbours in L. All other vertices are on one private side.
struct Side {
    int m,n;
    array<u32,24> rows{};
    bool operator<(const Side& b) const {return tie(m,n,rows)<tie(b.m,b.n,b.rows);}
    // Equivariant partition refinement. All choices in an unresolved cell
    // are tried, so tied vertices never lose a case.
    void canon(const Link &a,vector<u32> cells){
        for(int i=0;i<int(cells.size());i++){
            vector<u32> next;next.reserve(n);
            for(auto y:cells){
                if(!(y&(y-1))){next.push_back(y);continue;}
                u32 bins[25]={};
                while(y){int j=take(y);bins[count1(a.red[j]&cells[i])]|=1u<<j;}
                for(auto v:bins)if(v)next.push_back(v);
            }
            if(next.size()>cells.size()){cells.swap(next);i=-1;}
        }
        if(int(cells.size())==n){
            array<u32,24> out{};
            for(int i=0;i<n;i++){
                u32 r=a.red[countr_zero(cells[i])];
                for(int j=0;j<n;j++)if(r&cells[j])out[i]|=1u<<j;
                if(i==0 && out[0]>rows[0])return;
            }
            rows=min(rows,out);return;
        }
        int best=100,pos=-1;
        for(int i=0;i<int(cells.size());i++){
            int k=count1(cells[i]);if(k>1&&k<best)best=k,pos=i;
        }
        for(u32 z=cells[pos];z;){
            auto q=cells;u32 b=1u<<take(z);
            q[pos]^=b;q.insert(q.begin()+pos,b);canon(a,move(q));
        }
    }
    void init(const Link &a,int i,const Perm &p){
        vector<u32> cells;
        for(int j=0;j<7;j++)if(a.red[p[i]]>>p[j]&1)cells.push_back(1u<<p[j]);
        m=int(cells.size());n=count1(a.red[p[i]]);
        auto v=a.red[p[i]]&~127u;
        if(v)cells.push_back(v);
        rows.fill(~0u);canon(a,move(cells));
        assert(rows[0]!=~0u);
    }
};
struct Board{
    int m,x,y; // number of shared, private left, private right
    array<u32,24> a{},b{};
    Board(const Side &s,const Side &t){
        m=s.m;x=s.n-m;y=t.n-m;a=s.rows;b=t.rows;
        assert(m==t.m&&x>0&&y>0);
        for(int i=0;i<m;i++)assert(!((a[i]^b[i])&low(m)));
    }
};
inline ostream &operator<<(ostream &out,const Board&f){
    out<<f.m<<" "<<f.x<<" "<<f.y;
    for(int i=0;i<f.m+f.x;i++)out<<" "<<f.a[i];
    for(int i=0;i<f.m+f.y;i++)out<<" "<<f.b[i];
    return out;
}
struct Pool{
    map<Side,int> memo;
    vector<Side> sides;
    unordered_map<u64,int> cache;
    int get(const Link &a,int i,int k,int type){
        u64 h=u64(a.index)*65536+8*k+i;
        if(auto it=cache.find(h);it!=cache.end())return it->second;
        Side f;f.init(a,i,fam[type].aut[k]);
        auto [it,fresh]=memo.emplace(f,int(sides.size()));
        if(fresh)sides.push_back(f);
        cache.emplace(h,it->second);
        return it->second;
    }
};
// A clause forbids all free variables of an event taking colour c.
// Variables are x*y cross pairs in row-major order. Multiplicities are
// unnecessary for the zero-defect decision, but are retained here.
struct Clause{int c,n;u16 v[6];};
vector<Clause> formula(const Board& f){
    vector<Clause> cs;
    auto gen=[](const array<u32,24>& rows,int m,int n,bool r,int t,u32 z){
        vector<u32> list;
        u32 candidates=u32(low(m+n)^low(m));
        for(u32 w=z;w;){int i=take(w);candidates&=r?rows[i]:~rows[i];}
        auto dfs=[&](auto &&rec,u32 mask,u32 rest,int left)->void{
            if(left==0){list.push_back(mask>>m);return;}
            while(count1(rest)>=left){
                int h=take(rest);rec(rec,mask|(1u<<h),rest&(r?rows[h]:~rows[h]),left-1);
            }
        };
        dfs(dfs,0,candidates,t);
        return list;
    };
    for(int c=0;c<=1;c++){
        int n=c?4:5;
        for(u32 z=0;z<bit(f.m);z++){
            int rest=n-count1(z);if(rest<2)continue;
            bool ok=true;
            for(u32 r=z;r;){
                int i=take(r);if((c?~f.a[i]:f.a[i])&r){ok=false;break;}
            }
            if(!ok)continue;
            for(int k=1;k<rest;k++){
                auto left=gen(f.a,f.m,f.x,c,k,z);
                auto right=gen(f.b,f.m,f.y,c,rest-k,z);
                for(auto A:left)for(auto B:right){
                    Clause q{c,0,{}};
                    for(u32 s=A;s;){
                        int i=take(s);
                        for(u32 u=B;u;)q.v[q.n++]=u16(i*f.y+take(u));
                    }
                    cs.push_back(q);
                }
            }
        }
    }
    return cs;
}
