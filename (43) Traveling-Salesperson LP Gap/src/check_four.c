/* Finite induction for four labels. Standalone C11, no files,
   no discovery code, no canonicalization of a CHILD state.

   A word has one three-bit parity vector per block. The total in a
   block is the pair of odd rows; the other row has even multiplicity.
   We enumerate the first side up to simultaneous row and block
   permutations only. All second sides, both orders at a child, every
   label position, and every overlap are covered (see manuscript).
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>

#define CHECK(b) do { if (!(b)) {fprintf(stderr,"failed line %d\n",__LINE__);exit(1);} } while (0)
enum { N=4, M=1<<12, UNIT=1+8+64+512, T=3*UNIT,
       COMMON=1<<16, ALL=(1<<17)-1, NK=16524, NS=3036, NL=128 };
typedef uint16_t col;
typedef uint32_t req;
typedef struct {col v[4];} side;
/* The four-bit image of the nonzero patterns of a column. */
static unsigned char used[M],pop[M];
static side S[NS],K[NK],left[NL];
static int ns,nk,nl;

static int order(side a,side b) {
    for (int j=0;j<4;j++) if (a.v[j]!=b.v[j])
        return a.v[j]<b.v[j]?-1:1;
    return 0;
}
static side arrange(side q) {
    for (int i=0;i<4;i++) for (int j=i+1;j<4;j++)
        if (q.v[i]>q.v[j]) {
            col w=q.v[i];q.v[i]=q.v[j];q.v[j]=w;
        }
    return q;
}
/* Test minimality under reordering the blocks and swapping the
   odd rows in a block. All permutations are tried explicitly. */
static int minimal(side x) {
    for (int k=0;k<256;k++) {
        int set=0,b[4];
        for (int i=0;i<4;i++) {b[i]=k>>(2*i)&3;set|=1<<b[i];}
        if (set!=15) continue;
        for (int f=0;f<16;f++) {
            side y={{0}};
            for (int v=0;v<4;v++) for (int j=0;j<4;j++) {
                int z=x.v[v]>>(3*b[j])&7;
                if (f>>j&1) z=(z&4)|((z&1)<<1)|((z&2)>>1);
                y.v[v]|=(col)(z<<(3*j));
            }
            if (order(arrange(y),x)<0) return 0;
        }
    }
    return 1;
}
static void generate(void) {
    int p[256],len=0;
    for (int j=1;j<M;j++) {
        pop[j]=(j&1)+pop[j>>1];
        used[j]=((j&7)!=0)+2*used[j>>3];
    }
    for (int j=0;j<M;j++) {
        int ok=pop[used[j]]<=2;
        for (int i=0;i<4;i++) if (pop[j>>(3*i)&7]%2) ok=0;
        if (ok) {CHECK(len<256);p[len++]=j;}
    }
    for (int a=0;a<len;a++) for (int b=a;b<len;b++)
    for (int c=b;c<len;c++) for (int d=c;d<len;d++)
        if ((p[a]^p[b]^p[c]^p[d])==T) {
            side x={{p[a],p[b],p[c],p[d]}};
            CHECK(ns<NS); S[ns++]=x;
            if (minimal(x)) {CHECK(nl<NL);left[nl++]=x;}
        }
    /* Assign each of the eight odd rows its unique label.
       Try all possible assignments irrespective of the side list. */
    for (int h=0;h<65536;h++) {
        side k={{0}};
        int blanks=0,total=0,ok=1;
        for (int i=0;i<4;i++) {
            int a=h>>(4*i)&3,b=h>>(4*i+2)&3;
            k.v[a]|=1<<(3*i);
            k.v[b]|=2<<(3*i);
            if (a!=b) {k.v[a]|=4<<(3*i); k.v[b]|=4<<(3*i);}
            else blanks++;
        }
        for (int j=0;j<4;j++) {
            int r=pop[used[k.v[j]]];
            if (r>2) ok=0;
            total+=2-r;
        }
        if (ok) { CHECK(blanks==total&&nk<NK); K[nk++]=k; }
    }
    CHECK(nk==NK&&ns==NS&&nl>0);
    /* Deterministic mixing for faster witnesses. */
    uint32_t state=2026;
    for (int i=nk-1;i>0;i--) {
        state=1664525u*state+1013904223u;
        int j=(int)(state%(i+1));
        side z=K[j];K[j]=K[i];K[i]=z;
    }
}

/* No row renaming is needed. A label agrees with the total in
   exactly those blocks where the XOR difference is zero. */
static req accepted(side x,side y) {
    unsigned t=x.v[0]^x.v[1]^x.v[2]^x.v[3];
    CHECK(t==(unsigned)(y.v[0]^y.v[1]^y.v[2]^y.v[3]));
    if (used[t]!=15) return 0;
    unsigned u[4],v[4],l=0,r=0;
    for (int i=0;i<4;i++) {
        u[i]=15-used[x.v[i]^t];v[i]=15-used[y.v[i]^t];
        if (pop[u[i]]==2) l|=u[i];
        if (pop[v[i]]==2) r|=v[i];
    }
    req result=(!l||!r)?COMMON:0;
    for (int i=0;i<4;i++) for (int j=0;j<4;j++)
        if (pop[u[i]|v[j]]<=2) result|=1u<<(4*i+j);
    return result;
}

/* Child order is retained kept-old first, then incoming new.
   On the other side it is kept-new first, then incoming old. */
static void child(req *out,side L,int I,int A) {
    CHECK(pop[I]==pop[A]);
    side x={{0}},y={{0}};
    int f=0,g=4-pop[I];
    for (int i=0;i<4;i++) {
        if (I>>i&1) y.v[g++]=L.v[i];
        else x.v[f++]=L.v[i];
    }
    for (int j=0;j<nk;j++) {
        int c=f,d=0;
        for (int i=0;i<4;i++) {
            if (A>>i&1) x.v[c++]=K[j].v[i];
            else y.v[d++]=K[j].v[i];
        }
        out[j]=accepted(x,y);
    }
}

/* Test the 289 pairs of requests using a set of covered positions
   in each row. Entries never depend on how the groups are sorted. */
static uint64_t tests,probes;
static int maximum;
static void cover(const req *a,const req *b) {
    req rows[17]={0};
    int done=0;
    for (int k=0;k<nk;k++) {
        if (!a[k]||!b[k]) continue;
        for (int i=0;i<17;i++) if ((a[k]>>i&1)&&rows[i]!=ALL) {
            rows[i]|=b[k];
            done+=rows[i]==ALL;
        }
        if (done==17) {
            tests++;probes+=k+1;
            if (maximum<k+1) maximum=k+1;
            return;
        }
    }
    CHECK(0);
}
static req X[NL][16][NK], Y[16][16][NK];

static int first(int mask) {
    for (int i=0;i<4;i++) if (mask>>i&1) return i;
    return 4;
}

int main(void) {
    clock_t start=clock();
    generate();
    side init={{3,24,192,1536}};
    CHECK(accepted(init,init)==ALL);
    printf("sides=%d first_representatives=%d new_options=%d\n",ns,nl,nk);
    fflush(stdout);
    for (int l=0;l<nl;l++) for (int i=0;i<16;i++) if (pop[i]<=2)
        child(X[l][i],left[l],i,(1<<pop[i])-1);
    uint64_t kinds[2]={0};
    for (int r=0;r<ns;r++) {
        /* Precompute all needed right-hand results for this side. */
        for (int j=0;j<16;j++) if (pop[j]<=2)
            for (int c=0;c<=pop[j];c++) {
                int b=((1<<c)-1) | (16-(1<<(4-pop[j]+c)));
                CHECK(b>=0&&b<16&&pop[b]==pop[j]);
                child(Y[j][b],S[r],j,b);
            }
        for (int l=0;l<nl;l++) {
            req parent=accepted(left[l],S[r]);
            for (int i=0;i<16;i++) if (pop[i]<=2)
            for (int j=0;j<16;j++) if (pop[j]<=2)
            for (int c=0;c<=pop[i]&&c<=pop[j];c++) {
                int b=((1<<c)-1) | (16-(1<<(4-pop[j]+c)));
                CHECK(pop[b&((1<<pop[i])-1)]==c);
                int special=(pop[i]==1&&pop[j]==1&&c==1);
                req bit=special?1u<<(4*first(i)+first(j)):COMMON;
                if (parent&bit) {
                    kinds[special]++;
                    cover(X[l][i],Y[j][b]);
                }
            }
        }
        if (r%500==499) {
            printf("sides processed %d tests %"PRIu64" seconds %.2f\n",
                   r+1,tests,(double)(clock()-start)/CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }
    CHECK(kinds[0]+kinds[1]==tests);
    printf("FOUR_OK common=%"PRIu64" special=%"PRIu64" tests=%"PRIu64
           " future_pairs=%"PRIu64" inspected=%"PRIu64" longest=%d seconds=%.2f\n",
           kinds[0],kinds[1],tests,289*tests,probes,maximum,
           (double)(clock()-start)/CLOCKS_PER_SEC);
    return 0;
}
