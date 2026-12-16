/* A conditional four-label strategy. At a triangle we give advance
 * notice of the two incoming labels if the next exchange uses the
 * same single new label at both ends. The sibling may independently
 * have either kind of continuation. Candidate labels in K are ordered.
 */
#include <inttypes.h>
#define main fixed_strategy_main
#include "color_game.c"
#undef main
#if Q!=4
#error Only Q=4 supported here
#endif
enum {MAXK=16600, PERMS=24, NM=8, PLAIN=1<<16, EVERY=2*PLAIN-1};
typedef uint32_t Word;
typedef uint16_t Small;
static int ordc;
static side ordered[MAXK];
static int ordid[1<<16]; /* Encoding of four columns by their odd-row choices */
static int sizeK[3][3][3];
static Small reorderK[3][3][3][MAXK];
static int first[11],ns;
static int perms[24][4],rho[256];
static Small permMap[24][24][2][256],transpose[65536];
static int indices[Q][S],src[S*S],ordered_pairs[S*S],total_pairs;
static int8_t act[S*S];
static Word current[S*S],old[S*S];
static Word *sets;
static size_t calculations;

static int permcode(int a,int b,int c,int d){
    return a+4*b+16*c+64*d;
}
static int index_rank(side x){
    int r[4]={0};
    for(int j=0;j<4;j++)for(int i=0;i<j;i++)
        if(x.v[i]>x.v[j])r[i]++;else r[j]++;
    return rho[permcode(r[0],r[1],r[2],r[3])];
}
static int encode(side x){
    int v=0;
    for(int i=1;i<4;i++){
        unsigned a=x.v[i];
        /* Each of eight row positions is active on one label. */
        unsigned m=(a&1)|((a&2)<<1)|((a&4)<<2)|((a&8)<<3)|
                   ((a&16)<<4)|((a&32)<<5)|((a&64)<<6)|((a&128)<<7);
        v|=m*i;
    }
    return v;
}
static Word image(Word f,int a,int b){
    return (f&PLAIN)|permMap[a][b][0][f&255]|permMap[a][b][1][(f>>8)&255];
}
static void basemaps(void){
    int nr=0;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)
    for(int c=0;c<4;c++)if(a!=c&&b!=c){
        int d=6-a-b-c;
        perms[nr][0]=a;perms[nr][1]=b;perms[nr][2]=c;perms[nr][3]=d;
        rho[permcode(a,b,c,d)]=nr++;
    }
    ENSURE(nr==PERMS);
    for(int x=0;x<65536;x++){
        unsigned t=0;
        for(int j=0;j<16;j++)if(x>>j&1)t|=1<<(4*(j%4)+j/4);
        transpose[x]=t;
    }
    for(int a=0;a<24;a++)for(int b=0;b<24;b++)for(int h=0;h<2;h++)for(int z=0;z<256;z++){
        unsigned t=0;
        for(int j=0;j<8;j++)if(z>>j&1)t|=1<<(4*perms[a][j/4+2*h]+perms[b][j%4]);
        permMap[a][b][h][z]=t;
    }
    for(int i=0;i<nm;i++){
        if(nset[i]==2 && !(marks[i]&1))continue;
        first[ns++]=i;
    }
    ENSURE(ns==NM);
    for(int k=0;k<kcnt;k++)for(int r=0;r<PERMS;r++){
        side v;
        for(int i=0;i<4;i++)v.v[i]=sides[K_index[k]].v[perms[r][i]];
        int key=encode(v);
        if(ordid[key]){
            ENSURE(code(ordered[ordid[key]-1])==code(v));
            continue;
        }
        ENSURE(ordc<MAXK);
        ordered[ordc++]=v;ordid[key]=ordc;
    }
    for(int s=0;s<=2;s++)for(int t=0;t<=2;t++)
    for(int c=0;c<=s&&c<=t;c++){
        int p[4],j=0;
        for(int i=0;i<c;i++)p[j++]=i;
        for(int i=0;i<t-c;i++)p[j++]=3-i;
        for(int i=c;i<4-t+c;i++)p[j++]=i;
        ENSURE(j==4);
        for(int k=0;k<ordc;k++){
            side v;
            for(int h=0;h<4;h++)v.v[h]=ordered[k].v[p[h]];
            int y=ordid[encode(v)]-1;
            ENSURE(y>=0);
            reorderK[s][t][c][k]=y;
        }
        sizeK[s][t][c]=ordc;
    }
    printf("ordered=%d cases=%d\n",ordc,ns);
}
static void action_order(void){
    for(int j=0;j<Q;j++)for(int i=0;i<count;i++){
        side v=sides[i];
        for(int k=0;k<Q;k++){
            int e=v.v[k];
            if(!j){
                if((e&3)==1 || (e&3)==2)e^=3;
            }else{
                int x=2*j,y=x-2,z=((e>>x)^(e>>y))&3;
                e^=(z<<x)|(z<<y);
            }
            v.v[k]=e;
        }
        ENSURE(id(v)==permid[j][i]);
        indices[j][i]=index_rank(v);
    }
    for(int i=1;i<=orbits;i++){
        int r=rep[i];queue[0]=r;src[r]=-1;int m=1;
        for(int k=0;k<m;k++){
            int u=queue[k],a=u/count,b=u%count;
            for(int g=0;g<=Q;g++){
                int v=g==Q?b*count+a:permid[g][a]*count+permid[g][b];
                ENSURE(orbit[v]==i);
                if(v==r||src[v])continue;
                src[v]=u+1;act[v]=(int8_t)g;
                ordered_pairs[total_pairs++]=v;queue[m++]=v;
            }
        }
    }
    ENSURE(total_pairs+orbits==count*count);
}
static void copy_distributions(void){
    for(int j=0;j<total_pairs;j++){
        int v=ordered_pairs[j],u=src[v]-1,g=act[v];
        if(g==Q)current[v]=(current[u]&PLAIN)|transpose[current[u]&65535];
        else current[v]=image(current[u],indices[g][u/count],indices[g][u%count]);
    }
}
static Word *set_at(int a,int i){
    return sets+((size_t)a*ns+i)*ordc;
}
static void choices_at(int h,int ix){
    int mask=marks[first[ix]];
    Word *out=set_at(h,ix);
    for(int k=0;k<ordc;k++){
        side x=sides[h],y=ordered[k];
        int b=mask,j=0;
        while(b){
            int i=__builtin_ctz((unsigned)b);
            byte u=x.v[i];x.v[i]=y.v[j];y.v[j]=u;
            j++;b&=b-1;
        }
        byte t=x.v[0]^x.v[1]^x.v[2]^x.v[3];
        if(active[t]!=4){out[k]=0;continue;}
        for(int i=0;i<4;i++){
            x.v[i]=norm[t][x.v[i]];y.v[i]=norm[t][y.v[i]];
        }
        Word w=old[id(x)*count+id(y)];
        if(!w||w==EVERY||w==PLAIN){out[k]=w;continue;}
        int a=index_rank(x),c=index_rank(y);
        int *u=perms[a],*v=perms[c];
        int p=rho[permcode((u[0]==0?0:u[1]==0?1:u[2]==0?2:3),
                   (u[0]==1?0:u[1]==1?1:u[2]==1?2:3),
                   (u[0]==2?0:u[1]==2?1:u[2]==2?2:3),
                   (u[0]==3?0:u[1]==3?1:u[2]==3?2:3))];
        int z=rho[permcode((v[0]==0?0:v[1]==0?1:v[2]==0?2:3),
                   (v[0]==1?0:v[1]==1?1:v[2]==1?2:3),
                   (v[0]==2?0:v[1]==2?1:v[2]==2?2:3),
                   (v[0]==3?0:v[1]==3?1:v[2]==3?2:3))];
        out[k]=image(w,p,z);
    }
}
/* Can every ordered pair of future requests be served? */
static int covers(Word *X,Word *Y,Small *R){
    Word want[17];
    for(int j=0;j<17;j++)want[j]=EVERY;
    Word mask=EVERY;
    calculations++;
    for(int k=0;k<ordc;k++){
        Word a=X[k]&mask;
        if(!a)continue;
        Word b=Y[R[k]];
        if(!b)continue;
        if(a==mask&&b==EVERY)return 1;
        while(a){
            int j=__builtin_ctz(a);a&=a-1;
            want[j]&=~b;
            if(!want[j])mask^=1U<<j;
        }
        if(!mask)return 1;
    }
    return 0;
}
static Word evaluate(int h){
    Word bits=old[h];
    int a=h/count,b=h%count;
    for(int i=0;i<ns&&bits;i++)for(int j=0;j<ns&&bits;j++){
        int m=first[i],n=first[j],s=nset[m],t=nset[n];
        for(int d=0;d<=s&&d<=t;d++){
            Word r=(s==1&&t==1&&d==1)?
                    1U<<(4*__builtin_ctz((unsigned)marks[m])+__builtin_ctz((unsigned)marks[n])):PLAIN;
            if((bits&r) && !covers(set_at(a,i),set_at(b,j),reorderK[s][t][d]))bits^=r;
        }
    }
    return bits;
}
#if defined(TRIAL)
/* Additional test to explore convenient descriptions of a closed set.
   Current parent is known before choosing the new bundle. */
static int saturated[S],unionc[S];
static int pos[S][4];
static void loadprofile(void){
    for(int i=0;i<count;i++)for(int j=0;j<4;j++){
        int z=0;
        for(int h=0;h<4;h++)if((sides[i].v[j]>>(2*h)&3)==3)z|=1<<h;
        pos[i][j]=z;
        if(bit[z]==2)saturated[i]++,unionc[i]|=z;
    }
}
static Word trial(int a,int b){
    Word f=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)
        if(bit[pos[a][i]|pos[b][j]]<=2)f|=1<<(4*i+j);
    int test=1;
    if(TRIAL==1)test=!saturated[a]||!saturated[b];
    if(TRIAL==2)test=saturated[a]+saturated[b]<3;
    if(TRIAL==3)test=!saturated[a]||!saturated[b]||saturated[a]+saturated[b]<3;
    if(TRIAL==4)test=!saturated[a]||!saturated[b]||(unionc[a]!=15&&unionc[b]!=15);
    return f|(test?PLAIN:0);
}
#endif
int main(int argc,char **argv){
    ENSURE(argc==2);
    clock_t start=clock();
    setup();group();basemaps();action_order();
    size_t n=(size_t)count*count;
    sets=malloc(sizeof(Word)*count*ns*ordc);ENSURE(sets);
    for(size_t i=0;i<n;i++)current[i]=EVERY;
#if defined(TRIAL)
    loadprofile();
    for(int a=0;a<count;a++)for(int b=0;b<count;b++)current[a*count+b]=trial(a,b);
#endif
    for(int step=1;;step++){
        memcpy(old,current,sizeof(Word)*n);calculations=0;
        for(int a=0;a<count;a++)for(int i=0;i<ns;i++)choices_at(a,i);
        printf("built choices round %d in %.3f\n",step,(double)(clock()-start)/CLOCKS_PER_SEC);
        fflush(stdout);
        for(int r=1;r<=orbits;r++){
            int u=rep[r];current[u]=evaluate(u);
        }
        copy_distributions();
        long long changed=0,all=0,plain=0,partial=0;
        for(size_t i=0;i<n;i++){
            Word u=current[i];ENSURE(!(u&~old[i]));
            changed+=u!=old[i];all+=u==EVERY;plain+=(u&PLAIN)!=0;partial+=__builtin_popcount(u&65535);
        }
        printf("MARKS step=%d all=%lld common=%lld selected=%lld changed=%lld evaluations=%zu start=%x seconds=%.3f\n",
                step,all,plain,partial,changed,calculations,current[init],(double)(clock()-start)/CLOCKS_PER_SEC);
        fflush(stdout);
        if(current[init]!=EVERY)return 2;
        if(!changed)break;
    }
    FILE *out=fopen(argv[1],"wb");ENSURE(out);
    for(int i=1;i<=orbits;i++){
        int k=rep[i];
        fprintf(out,"%"PRIu32" %"PRIu32" %u\n",code(sides[k/count]),code(sides[k%count]),current[k]);
    }
    ENSURE(!fclose(out));
    return 0;
}
