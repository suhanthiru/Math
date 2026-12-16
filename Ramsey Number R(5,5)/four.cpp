#include <algorithm>
#include <bit>
#include <fstream>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;
using U=uint64_t;
constexpr U bit(int i){return U(1)<<i;}
const U all=bit(43)-1;
int cnt(U x){return popcount(x);}
int first(U x){return countr_zero(x);}
int P(int a,int b){
    int d=abs(a-b);d=min(d,43-d);
    if(d==5)return -1;
    return (bit(1)|bit(2)|bit(3)|bit(9)|bit(11)|bit(12)|bit(13)|bit(15)|bit(18)|bit(20)) >> d & 1;
}
struct Clause{U S;int c;};
vector<Clause> fixed4;
U core;
long long nodes;
vector<U> one;
// For one added vertex, enumerate every set of red contacts to the core
// which matches at most one entirely fixed monochromatic quartet.
// Keep separate occurrences even when some literals have been assigned.
void soft(U r,U b,const vector<Clause>& clauses, int budget){
    nodes++;
    U todo=core^r^b;
    U force[2]={0,0},force2[2]={0,0};int score[43]={};
    vector<Clause> pending;pending.reserve(clauses.size());
    for(auto [s,c]:clauses){
        if(s&(c?b:r))continue;
        U t=s&todo;
        if(!t){if(--budget<0)return;continue;}
        if(!(t&(t-1))){force2[1-c]|=force[1-c]&t;force[1-c]|=t;}
        pending.push_back({t,c});
        int weight=1<<(2*(4-cnt(t)));
        while(t){score[first(t)]+=weight;t&=t-1;}
    }
    if(cnt(force[0]&force[1])>budget)return;
    if(!todo){one.push_back(r);return;}
    if(!budget&&(force[0]|force[1]))return soft(r|force[1],b|force[0],pending,0);
    if(force2[0]&force2[1])return;
    if(force2[0]|force2[1])return soft(r|force2[1],b|force2[0],pending,1);
    int pick=first(todo);
    for(U z=todo;z;z&=z-1)if(score[first(z)]>score[pick])pick=first(z);
    soft(r|bit(pick),b,pending,budget);soft(r,b|bit(pick),pending,budget);
}

struct Pattern{ U mask; int c; };
struct Item{ U S,holes; int c; };
vector<Item> pool[6],inside[6];
// Potential monochromatic subsets of the old vertices. Bit x of holes
// is edge {x,x+5}. Sets on which both colours remain possible occur twice.
void precompute(){
    for(int k=1;k<=5;k++){
        for(U s=bit(k)-1;s<=all;){
            int colors=0;U holes=0;
            for(U x=s;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1){
                int a=first(x),b=first(y),c=P(a,b);
                if(c<0) holes|=bit(b-a==5?a:b);
                else colors|=1<<c;
            }
            for(int c=0;c<2;c++)if(!(colors&(1<<(1-c))))pool[k].push_back({s,holes,c});
            U a=s&(-s),b=s+a;s=b|(((b^s)/a)>>2);
        }
    }
}
// Constant cost plus unary patterns of each colour, with counts capped at 2.
struct State{
    U seen[2]={},twice[2]={};int cost=0;
    bool add(U mask,int c){
        if(!mask)return ++cost<2;
        if(mask&(mask-1))abort();
        twice[c]|=seen[c]&mask;seen[c]|=mask;return true;
    }
};
long long visits,passes,checks;
vector<vector<Pattern>> single;
ofstream logFile;
// Residual decision search. A variable seen with both signs must cost at
// least one. When that consumes the budget all unopposed demands bind.
int exact(const vector<Pattern> &f,State st,U r=0,U b=0){
    checks++;
    if(st.cost>1)return 0;
    for(;;){
        State t=st;U todo=0;
        t.cost+=cnt(r&t.seen[1])+cnt(b&t.seen[0]);
        if(t.cost>1 || (r&t.twice[1]) || (b&t.twice[0]))return 0;
        for(int c=0;c<2;c++){t.seen[c]&=~(r|b);t.twice[c]&=~(r|b);}
        for(auto [s,c]:f){
            if(s&(c?b:r))continue;
            s&=~(r|b);
            if(!s||(s&(s-1))==0){if(!t.add(s,c))return 0;}else todo|=s;
        }
        int lb=t.cost+cnt(t.seen[0]&t.seen[1]);
        if(lb>1)return 0;
        U x=(lb==1?t.seen[0]&~t.seen[1]:0)|t.twice[0];
        U y=(lb==1?t.seen[1]&~t.seen[0]:0)|t.twice[1];
        if((x&y)|(x&b)|(y&r))return 0;
        if((x&~r)|(y&~b)){r|=x;b|=y;continue;}
        if(!todo)return 1;
        U z=todo&(-todo);
        return exact(f,st,r|z,b)||exact(f,st,r,b|z);
    }
}
vector<Pattern> patterns;
vector<U> chosen;
int sizeGoal;
U internalEdge[8][8];
// New five-sets are partitioned by their last added vertex, and then
// by which of its predecessors they include. Reuse the one-row terms.
bool addTerms(int k,State &st,int index){
    for(auto [m,c]:single[index]){
        if(m&(m-1))patterns.push_back({m,c});
        else if(!st.add(m,c))return false;
    }
    int i=k-1;
    for(int sub=1;sub<(1<<i);sub++){
        int a=4-cnt(sub);

        U mask=0,R=chosen[i],B=core^R;
        for(int x=0;x<i;x++)if(sub&(1<<x)){
            R&=chosen[x];B&=~chosen[x];mask|=internalEdge[x][i];
            for(int y=0;y<x;y++)if(sub&(1<<y))mask|=internalEdge[y][x];
        }

        for(auto [s,h,c]:inside[a])if(!(s&~(c?R:B))){
            U v=h|mask;
            if(!(v&(v-1))){if(!st.add(v,c))return false;}
            else patterns.push_back({v,c});
        }
    }
    return true;
}
void extend(int start,State st){
    int k=int(chosen.size());
    if(k==sizeGoal){
        cout<<"OPEN";for(auto x:chosen)cout<<" "<<x;cout<<endl;exit(2);
    }
    for(int i=start;i<int(one.size());i++){
        size_t len=patterns.size();chosen.push_back(one[i]);State t=st;visits++;
        if(addTerms(k+1,t,i)&&exact(patterns,t)){
            passes++;extend(i,t);
        }
        patterns.resize(len);chosen.pop_back();
    }
}
void trial(U missing){
    core=all^missing;
    vector<Clause> f;
    for(auto e:fixed4)if(!(e.S&missing))f.push_back(e);
    nodes=visits=passes=checks=0;
    one.clear();soft(0,0,f,1);
    sort(one.begin(),one.end());
    cout<<missing;
    for(U x:one)cout<<" "<<x;
    cout<<endl;
    for(int i=1;i<=5;i++){
        inside[i].clear();
        for(auto q:pool[i])if(!(q.S&missing))inside[i].push_back(q);
    }
    sizeGoal=cnt(missing);
    int var=43;
    for(int i=1;i<sizeGoal;i++)for(int j=0;j<i;j++)internalEdge[j][i]=bit(var++);
    patterns.clear();State st;
    for(auto [s,h,c]:inside[5]){
        if(h&(h-1))patterns.push_back({h,c});else st.add(h,c);
    }
    single.clear();
    for(U r:one){
        single.emplace_back();
        for(auto [s,h,c]:inside[4])if(!(s&(c?(core^r):r)))single.back().push_back({h,c});
    }
    extend(0,st);
    logFile<<missing<<" "<<nodes<<" "<<one.size()<<" "<<visits<<" "<<passes<<" "<<checks<<endl;
}
int main(int argc,char**argv){
    if(argc!=2){cerr<<"Usage: four run.log > rows.cert\n";return 1;}
    logFile.open(argv[1]);if(!logFile)return 1;
    int cases=0;
    for(int i=0;i<43;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)for(int l=0;l<k;l++){
        int c=P(i,j);if(c>=0&&P(i,k)==c&&P(i,l)==c&&P(j,k)==c&&P(j,l)==c&&P(k,l)==c)
          fixed4.push_back({bit(i)|bit(j)|bit(k)|bit(l),c});
    }
    precompute();
    int n=4;
    for(U s=bit(n)-1;s<bit(43);){
        if(s&1){
            U best=s;
            for(U z=s;z;z&=z-1){
                int i=first(z);
                U r=((s>>i)|(s<<(43-i)))&all;
                if(r<best){best=r;break;}
                U rev=1;for(U m=r^1;m;m&=m-1)rev|=bit(43-first(m));
                if(rev<best){best=rev;break;}
            }
            if(best==s){trial(s);cases++;}
        }
        U a=s&(-s),b=s+a;s=b|(((b^s)/a)>>2);
    }
    if(cases!=1540 || !logFile || !cout)return 1;
    cerr<<"Closed all 1540 cases.\n";
}
