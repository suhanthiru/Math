#pragma once
// All maximal tetrahedron-free multiset templates on seven colours.
// Orientation first. No performance heuristics enter the coverage tests.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using Order=array<int,6>;
using Rows=array<int,7>;
static inline int pop(U v){return __builtin_popcountll(v);}
static inline int bitno(U v){return __builtin_ctzll(v);}
static inline U lo(U v){return v & -v;}
static constexpr int pairno(int i,int j){return (j*(j-1))/2+i;} // i<j
static constexpr int tri(int i,int j,int k){return k*(k-1)*(k-2)/6+pairno(i,j);} // i<j<k
static constexpr int pow3(int k){return k?3*pow3(k-1):1;}
static constexpr U all=(1ULL<<35)-1;
static int tern[22];
static U triple[7][7][7];
static int faces[35][3];
static U forb[35];
static void setup() {
    for(int i=0;i<=21;i++) tern[i]=pow3(min(i,19));
    int it=0;
    for(int k=0;k<7;k++) for(int j=0;j<k;j++) for(int i=0;i<j;i++){
        int t=tri(i,j,k);
        faces[t][0]=i;faces[t][1]=j;faces[t][2]=k;
        triple[i][j][k]=triple[i][k][j]=triple[j][i][k]=triple[j][k][i]=triple[k][i][j]=triple[k][j][i]=1ULL<<t;
        for(int h=0;h<i;h++) forb[it++]=triple[h][i][j]|triple[h][i][k]|triple[h][j][k]|triple[i][j][k];
    }
    assert(it==35);
}
static void unpack(int t,int n,Rows& r){
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        int d=t%3;t/=3;
        if(d==1) r[i]|=1<<j;
        if(d==2) r[j]|=1<<i;
    }
}
static void attach(Rows& r,int x) {
    for(int j=0;j<6;j++,x/=3){
        if(x%3==1)r[j]|=64;
        if(x%3==2)r[6]|=1<<j;
    }
}
static bool arc(const Rows&r,int i,int j){return (r[i]>>j)&1;}
static int dir(const Rows&r,int i,int j){return arc(r,i,j)+2*arc(r,j,i);}
static U directed(const Rows&r){
    U a=0;for(int i=0;i<7;i++)a|=U(r[i])<<(7*i);return a;
}
static int pack6(const Rows&r,const Order&p) {
    int t=0;
    for(int i=5;i>=1;i--)for(int j=i-1;j>=0;j--)t=3*t+dir(r,p[j],p[i]);
    return t;
}
static int linkcode(const Rows&r,const Order& p,int v) {
    int t=0;
    for(int i=5;i>=0;i--)t=3*t+dir(r,p[i],v);
    return t;
}
struct Base {
    int code;
    Rows r;
    vector<int> autos;
    array<uint16_t,729> canon;
    array<uint16_t,729> stab;
};
struct Orientations {
    vector<Order> perms;
    vector<uint32_t> lookup;
    vector<Base> bases;
    array<Order,7> without;
    Orientations():lookup(pow3(15),0) {
        Order p{0,1,2,3,4,5};
        do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
        for(int d=0;d<7;d++) for(int k=0;k<6;k++) without[d][k]=k+(k>=d);
        for(int t=0;t<pow3(15);t++) {
            if(lookup[t])continue;
            uint32_t key=uint32_t(bases.size()+1)<<10;
            Base b; b.code=t;b.r.fill(0);unpack(t,6,b.r);
            for(int i=0;i<720;i++){
                int u=pack6(b.r,perms[i]);
                if(u==t)b.autos.push_back(i);
                if(!lookup[u])lookup[u]=key|i;
                assert((lookup[u]>>10)==(key>>10));
            }
            for(int x=0;x<729;x++){
                int best=x,stab=0;
                if(b.autos.size()==1) stab=1;
                else{
                    Rows s=b.r;attach(s,x);
                    for(int i:b.autos){
                        int y=linkcode(s,perms[i],6);best=min(best,y);
                        if(y==x) stab++;
                    }
                }
                b.canon[x]=best;b.stab[x]=stab;
            }
            bases.push_back(std::move(b));
        }
        U mass=0;
        for(auto& b:bases){assert(720%b.autos.size()==0);mass+=720/b.autos.size();}
        assert(mass==pow3(15));
    }
    // (canon of deletion, canon of link in those coordinates) is a complete invariant
    // up to rooted isomorphism. lookup[t] includes a map from t to its representative.
    int automorphisms(int i,int x,const Rows&r) const {
        int ties=1;
        for(int v=0;v<6;v++){
            int six=pack6(r,without[v]);
            uint32_t entry=lookup[six];
            int idx=int(entry>>10)-1;
            if(idx<i)return 0;
            if(idx>i)continue;
            const Order &p=perms[entry&1023];
            int y=0;
            for(int j=0;j<6;j++)
                y+=tern[p[j]]*dir(r,without[v][j],v);
            int best=bases[i].canon[y];
            if(best<x)return 0;
            ties+=(best==x);
        }
        int aut=ties*bases[i].stab[x];
        assert(5040%aut==0);
        return aut;
    }
};
// Depth-first enumeration of inclusion-maximal rainbow sets.
// Each missing arc must be blocked by its reverse or by a present rainbow.
// Every allowed but omitted rainbow has to complete a tetrahedron.
template<class Visitor> struct Enumeration {
    Visitor& visit;
    U need[42],bad[35],original;
    int nn,nb;
    U accepted;
    const Rows *rows;
    void branch(U e,U fixed,int start){
        for(int i=start;i<nb;i++){
            U t=bad[i];
            if((e&t)!=t)continue;
            for(U f=t&~fixed;f;f&=f-1){
                U bit=lo(f);
                branch(e^bit,fixed,i+1);
                fixed|=bit;
            }
            return;
        }
        for(int i=0;i<nn;i++)if(!(e&need[i]))return;
        // The fourth side is necessary for every deletion. Compute the union
        // of all single missing bits over the original forbidden four-sets.
        U omitted=original^e;
        for(int j=0;j<nb && omitted;j++){
            U miss=bad[j]&~e;
            if(!(miss&(miss-1)))omitted&=~miss;
        }
        if(omitted)return;
        ++accepted;
        visit.process(*rows,e);
    }
    U run(const Rows&r){
        rows=&r;nn=nb=0;
        U a=all;
        for(int i=0;i<7;i++)for(int s=r[i];s;s&=s-1)
            for(int t=s&(s-1);t;t&=t-1)a&=~triple[i][bitno(s)][bitno(t)];
        U fixed=0;
        for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j && !dir(r,i,j)){
            U w=0;
            for(int t=r[i];t;t&=t-1)w|=triple[i][j][bitno(t)];
            w&=a;
            if(!w)return 0;
            if(!(w&(w-1)))fixed|=w;
            else need[nn++]=w;
        }
        for(U q:forb)if((a&q)==q){
            if((fixed&q)==q)return 0;
            bad[nb++]=q;
        }
        original=a;accepted=0;
        branch(a,fixed,0);
        return accepted;
    }
};
struct Count {
    U orientations=0,omass=0,used=0,records=0,labelled=0;
    void merge(const Count& c){
        orientations+=c.orientations;omass+=c.omass;used+=c.used;records+=c.records;labelled+=c.labelled;
    }
    ostream& write(ostream&o)const{
        return o<<"orientation_orbits "<<orientations<<" orientation_mass "<<omass
         <<" productive "<<used<<" records "<<records<<" labelled "<<labelled;
    }
};
template<class Visitor> Count run_base(const Orientations& alg,int i,Visitor &visit) {
    Count count;
    const auto &b=alg.bases[i];
    Enumeration<Visitor> en{visit};
    for(int x=0;x<729;x++){
        if(b.canon[x]!=x)continue;
        Rows r=b.r;attach(r,x);
        int aut=alg.automorphisms(i,x,r);if(!aut)continue;
        ++count.orientations;count.omass+=5040/aut;
        U m=en.run(r);
        count.used+=m!=0;
        count.records+=m;count.labelled+=m*(5040/aut);
    }
    return count;
}
