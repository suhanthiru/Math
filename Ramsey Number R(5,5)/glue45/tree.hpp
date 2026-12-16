#pragma once
#include "form.hpp"
// Return a preorder refutation tree. The leaf byte 255 means that the
// path assignment gives a unit conflict. The left branch sets blue.
struct Search{
    static constexpr int maxvar=145;
    struct Term{int n,last;};
    vector<Term> lens;
    const vector<Clause>& cs;
    vector<int> occ[maxvar][2];
    int val[maxvar],trail[maxvar],head=0,size=0,vars;
    int cap,visited=0;
    vector<u8> tree;
    Search(int v,const vector<Clause>& c,int limit):cs(c),vars(v),cap(limit){
        assert(v<maxvar);fill(val,val+maxvar,-1);
        for(int i=0;i<int(c.size());i++){
            auto &q=c[i];int x=0;
            assert(q.n>=1&&q.n<=6);
            for(int j=0;j<q.n;j++){
                int a=q.v[j];assert(a<v);occ[a][q.c].push_back(i);x^=a;
            }
            lens.push_back({q.n,x});
        }
    }
    void assign(int i,int c){
        assert(val[i]<0);val[i]=c;trail[size++]=i;
    }
    bool propagate(){
        while(head<size){
            int p=trail[head++],c=val[p];bool good=true;
            for(int i:occ[p][c]){
                auto &t=lens[i];t.last^=p;t.n--;
                if(t.n==1){
                    if(val[t.last]<0)assign(t.last,1-c);
                    else if(val[t.last]==c)good=false;
                }else if(t.n==0)good=false;
            }
            if(!good)return false;
        }
        return true;
    }
    void undo(int k){
        while(head>k){
            int p=trail[--head];
            for(int i:occ[p][val[p]]){
                lens[i].n++;lens[i].last^=p;
            }
        }
        while(size>k)val[trail[--size]]=-1;
    }
    int choose(){
        int score[maxvar][2]={};
        for(int i=0;i<int(cs.size());i++){
            int n=lens[i].n;
            if(n<2)continue;
            auto &q=cs[i];
            bool sat=false;
            for(int j=0;j<q.n;j++)if(val[q.v[j]]==1-q.c){sat=true;break;}
            if(sat)continue;
            int d=1<<(2*(6-n));
            for(int j=0;j<q.n;j++)if(val[q.v[j]]<0)score[q.v[j]][q.c]+=d;
        }
        long long best=0;int pick=-1;
        for(int k=0;k<vars;k++)if(val[k]<0){
            long long a=score[k][0],b=score[k][1],p=(a+16)*(b+16)-256;
            if(p>best){best=p;pick=k;}
        }
        return pick;
    }
    // 0 UNSAT, 1 SAT, 2 resource cap. Only 0 yields a certificate.
    int dfs(){
        if(++visited>cap)return 2;
        if(!propagate()){tree.push_back(255);return 0;}
        int i=choose();if(i<0)return 1;
        int k=size;
        tree.push_back(u8(i));
        for(int c=0;c<2;c++){
            assign(i,c);int ans=dfs();undo(k);
            if(ans)return ans;
        }
        return 0;
    }
    int run(){
        for(auto &q:cs)if(q.n==1){
            if(val[q.v[0]]==q.c){tree.push_back(255);return 0;}
            if(val[q.v[0]]<0)assign(q.v[0],1-q.c);
        }
        return dfs();
    }
    string proof(){
        string result;result.reserve(2*tree.size());
        for(auto v:tree){result.push_back("0123456789abcdef"[v>>4]);result.push_back("0123456789abcdef"[v&15]);}
        return result;
    }
};
