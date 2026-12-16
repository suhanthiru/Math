/* Optional search accelerator. No negative conclusion depends on this code.
   Build e.g. cc -O3 -march=native -shared -fPIC code/arc.c -o tmp/arc.so */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned long long bits;
typedef struct {bits a,b,c,d;} label;
typedef struct {int x,y,d;} edge;
static inline int offbox(label x,label lo,label hi) {
    return __builtin_popcountll((x.a&~hi.a)|(lo.a&~x.a))+
           __builtin_popcountll((x.b&~hi.b)|(lo.b&~x.b))+
           __builtin_popcountll((x.c&~hi.c)|(lo.c&~x.c))+
           __builtin_popcountll((x.d&~hi.d)|(lo.d&~x.d));
}
EXPORT int seedbox(int n,int ne,const edge *E,const label *P,int *S,int *C,int *D){
    for(int j=0;j<ne;j++){
        edge h=E[j];
        for(int k=0;k<2;k++){
            int x=k?h.x:h.y,y=k?h.y:h.x;
            label lo=P[S[y]],hi=P[S[y+1]-1];
            int *z=D+S[x];int p=0;
            for(int a=0;a<C[x];a++)if(offbox(P[z[a]],lo,hi)<=h.d)z[p++]=z[a];
            C[x]=p;
            if(!p)return x;
        }
    }
    return -1;
}
static inline int dist(label a,label b) {
    return __builtin_popcountll(a.a^b.a)+__builtin_popcountll(a.b^b.b)+
           __builtin_popcountll(a.c^b.c)+__builtin_popcountll(a.d^b.d);
}
static inline int shrink(int *a,int na,int *b,int nb,int d,const label *L){
    int p=0,t=0;
    for (int i=0;i<na;i++) {
        label x=L[a[i]];
        while(t+1<nb && b[t+1]<=a[i])t++;
        if (b[t]==a[i] || dist(x,L[b[t]])<=d){ a[p++]=a[i];continue; }
        for(int k=1;k<nb;k++){
            if(t>=k && dist(x,L[b[t-k]])<=d){a[p++]=a[i];break;}
            if(t+k<nb && dist(x,L[b[t+k]])<=d){a[p++]=a[i];break;}
        }
    }
    return p;
}
/* Satisfiability-preserving deletion of unsupported labels. Each trace entry
   means the domain at x was narrowed using that at y. */
EXPORT int propagate(int nv, int ne,const edge* E,const label *L,const int *start,
                     int *n,int *dom,int max,int *trace,int *len,int cap,int *stamp){
    int count=0,seq=1;
    for (int i=0;i<nv;i++)stamp[i]=1;
    for(int i=0;i<nv;i++)if(!n[i])return i;
    for(;;){
        int bound=seq;
        for(int j=0;j<ne;j++){
            int x=E[j].x, y=E[j].y;
            if(n[x]>max || n[y]>max || (stamp[x]<seq && stamp[y]<seq)) continue;
            for(int dir=0;dir<2;dir++){
                int u=dir?y:x,v=dir?x:y;
                if(stamp[v]<seq)continue;
                int q=shrink(dom+start[u],n[u],dom+start[v],n[v],E[j].d,L);
                if(q<n[u]){
                    if (count<cap) {trace[2*count]=u;trace[2*count+1]=v;}
                    ++count;
                    stamp[u]=++bound;
                    n[u]=q;
                    if(!q){*len=count;return u;}
                }
            }
        }
        if(seq==bound)break;
        int old=seq; seq=bound;
        for(int i=0;i<nv;i++)if(stamp[i]>old)stamp[i]=seq;
    }
    *len=count;
    return -1;
}
/* Emit the list of bits in a packed bitset, or skip rows larger than cap. */
EXPORT int extract(const bits *in,int words,int *out,int cap){
    int p=0;
    for(int j=0;j<words;j++){
        bits w=in[j];
        while(w){
            if(p>=cap)return -1;
            out[p++]=64*j+__builtin_ctzll(w);
            w&=w-1;
        }
    }
    return p;
}
EXPORT int degrees(const int *a,int na,const int *b,int nb,int d,const label *L,int *A){
    int k=0;
    for(int i=0;i<na;i++)for(int j=0;j<nb;j++)if(dist(L[a[i]],L[b[j]])<=d){A[2*k]=i;A[2*k+1]=j;k++;}
    return k;
}
