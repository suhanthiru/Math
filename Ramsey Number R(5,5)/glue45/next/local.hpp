#pragma once
#include "filter.hpp"
#include "../tree.hpp"
struct Half8{
    // Ordered overlap: vertices of L red-adjacent to z in their target order.
    vector<Side> sides;
    map<Side,int> ids;
    unordered_map<u64,int> cache;
    const Summary &s;
    explicit Half8(const Summary& src):s(src){}
    int get(int idx,int p,int z){
        u64 k=u64(idx)<<24|u64(p)<<4|z;
        if(auto it=cache.find(k);it!=cache.end())return it->second;
        const auto& mk=s.marks[idx];auto &g=entries[mk.row];
        const auto& q=s.f.orientations[p];
        Link link;
        copy(g.r,g.r+24,link.red);
        Side f;
        int w=mk.labels[q[z]];
        vector<u32> cells;
        for(u32 v=s.f.r[z];v;){
            int x=mk.labels[q[take(v)]];
            assert(g.r[w]>>x&1);cells.push_back(1u<<x);
        }
        f.m=int(cells.size());f.n=count1(g.r[w]);
        cells.push_back(g.r[w]&~mk.mask());
        assert(count1(cells.back())==f.n-f.m);
        f.rows.fill(~0u);f.canon(link,move(cells));
        assert(f.rows[0]!=~0u);
        auto [it,fresh]=ids.try_emplace(f,int(sides.size()));
        if(fresh)sides.push_back(f);
        cache.emplace(k,it->second);
        return it->second;
    }
    u64 key(int i,int j,int p,int z){
        int a=get(i,0,z),b=get(j,p,z);
        if(a>b)swap(a,b);
        return (u64(a)<<32)|b;
    }
    Board board(u64 k)const{return Board(sides[k>>32],sides[u32(k)]);}
};
struct Trials{
    u64 hits=0,open=0,lookups=0,nodes=0,solved=0,limit=0,sat=0;
    int maxnodes=0;
    u64 reasons[9][25]{};
    Trials &operator+=(const Trials &a){
        hits+=a.hits;open+=a.open;lookups+=a.lookups;nodes+=a.nodes;
        solved+=a.solved;limit+=a.limit;sat+=a.sat;
        maxnodes=max(maxnodes,a.maxnodes);
        for(int i=0;i<9;i++)for(int j=0;j<=24;j++)reasons[i][j]+=a.reasons[i][j];
        return *this;
    }
};
struct Pilot{
    const Summary &s;
    Half8 h;
    unordered_map<u64,int> cache;
    Trials stats;
    int limit;
    explicit Pilot(const Summary &summary,int budget):s(summary),h(s),limit(budget){
        assert(s.f.orientations[0]==id8);
    }
    int count(int i,int j,int p,int z)const{
        return count1(s.f.r[z])+s.rows[i].a[z]+s.rows[j].a[s.f.orientations[p][z]];
    }
    int score(int i,int j,int p,int z)const{
        int m=count1(s.f.r[z]),n=count(i,j,p,z);
        // Prefer shared sets of order >=3 and few free edges.
        int bonus=n>=23&&m>=2?80:(n>=22&&m>=2?40:0);
        return bonus+5*m+3*n;
    }
    bool decide(int i,int j,int p,ostream &out){
        stats.hits++;
        array<int,8> order;
        for(int z=0;z<8;z++)order[z]=z-16*score(i,j,p,z);
        sort(order.begin(),order.end());
        for(int encoded:order){
            int z=encoded&15,m=count1(s.f.r[z]),n=count(i,j,p,z);
            assert(n<=24);
            if(n<21||m<2)continue;
            u64 k=h.key(i,j,p,z);
            stats.lookups++;
            auto [it,fresh]=cache.emplace(k,-1);
            if(fresh){
                Board b=h.board(k);
                assert(b.x+b.m+b.y==n);
                auto cs=formula(b);Search solver(b.x*b.y,cs,limit);
                int r=solver.run();it->second=r;
                if(!r){
                    stats.solved++;stats.nodes+=solver.visited;
                    stats.maxnodes=max(stats.maxnodes,solver.visited);
                    stats.reasons[m][n]++;
                    if(out)out<<b<<" "<<solver.proof()<<"\n";
                }else (r==1?stats.sat:stats.limit)++;
            }
            if(!it->second)return true;
        }
        stats.open++;return false;
    }
};
