/* One extra step of branch information in the color game.
   Separate the possible boundary states by the pattern of exchanges
   at the next triangle. Each child profile is supplied in advance.
   Compile for four labels with -DPROFILE=1 etc. */
#define main old_game_main
#include "color_game.c"
#undef main
#ifndef PROFILE
#define PROFILE 1
#endif
#if PROFILE==1 || PROFILE==2 || PROFILE==3 || PROFILE==4
#define B 2
#elif PROFILE==5
#define B 3
#elif PROFILE==6
#define B 5
#else
#define B 8
#endif
static int profile(int a,int b,int c){
    int s=a<b?a:b,t=a<b?b:a;
#if PROFILE==1
    return s==1 && t==1 && c==1;
#elif PROFILE==2
    return s==2 && c!=1;
#elif PROFILE==3
    (void)c;return s==1 && t==1;
#elif PROFILE==4
    (void)c;return t==2;
#elif PROFILE==5
    if(s==2 && c!=1)return 2;
    return s==1 && t==1 && c==1;
#elif PROFILE==6
    if(s==2)return c==1?1:2;
    if(s==1 && t==1)return 3+c;
    return 0;
#else
    if(!s)return t;
    if(s==1)return t==1?3+c:5;
    return c==1?6:7;
#endif
}
static byte more[B][S][M][K], before[B][S*S], after[B][S*S];
static byte types[3][3][3];
static void multiple(void){
    for(int i=0;i<count;i++)for(int j=0;j<nm;j++){
        int z=nset[j];
        for(int k=0;k<kcnt;k++){
            int flag[B]={0};
            for(int h=0;h<L[z];h++){
                side a=sides[i],b=sides[K_index[k]];
                int t=0,x=marks[j],y=masks[z][h];
                while(x){
                    int r=__builtin_ctz((unsigned)x),s=__builtin_ctz((unsigned)y);
                    byte c=a.v[r];a.v[r]=b.v[s];b.v[s]=c;
                    x&=x-1;y&=y-1;
                }
                for(int r=0;r<Q;r++)t^=a.v[r];
                if(active[t]<Q)continue;
                for(int r=0;r<Q;r++){
                    a.v[r]=norm[t][a.v[r]];b.v[r]=norm[t][b.v[r]];
                }
                int p=id(a)*count+id(b);
                for(int r=0;r<B;r++)if(before[r][p])flag[r]|=1<<h;
            }
            for(int r=0;r<B;r++)more[r][i][j][k]=flag[r];
        }
    }
}
static int query(int a,int b,int available){
    for(int i=0;i<nm&&available;i++)for(int j=0;j<nm&&available;j++){
        int s=nset[i],t=nset[j],goal=0;
        for(int c=0;c<=s&&c<=t;c++)if(available&types[s][t][c])goal|=1<<c;
        if(!goal)continue;
        for(int u=0;u<B&&goal;u++)for(int v=0;v<B&&goal;v++){
            const byte *x=more[u][a][i],*y=more[v][b][j];
            int remaining=goal;
            for(int k=0;k<kcnt && remaining;k++)remaining&=~combo[s][t][x[k]][y[k]];
            if(remaining){
                for(int c=0;c<3;c++)if(remaining>>c&1)available&=~types[s][t][c];
                for(int c=0;c<3;c++)if(!(available&types[s][t][c]))goal&=~(1<<c);
            }
        }
    }
    return available;
}

int main(int argc,char **argv){
    ENSURE(argc==2);
    clock_t start=clock();
    setup();group();
    int n=count*count;
    for(int s=0;s<=Q/2;s++)for(int t=0;t<=Q/2;t++)
        for(int c=0;c<=s && c<=t;c++)types[s][t][c]=1<<profile(s,t,c);
    for(int r=0;r<B;r++)memset(after[r],1,n);
    for(int round=1;;round++){
        for(int r=0;r<B;r++)memcpy(before[r],after[r],n);
        multiple();
        for(int i=1;i<=orbits;i++){
            int u=rep[i],set=0;
            for(int r=0;r<B;r++)set|=before[r][u]<<r;
            int take=query(u/count,u%count,set);
            for(int r=0;r<B;r++)after[r][u]=(take>>r)&1;
        }
        int roots=0,removed=0;
        printf("PROFILE=%d round=%d",PROFILE,round);
        for(int r=0;r<B;r++){
            int alive=0;
            for(int i=0;i<n;i++){
                after[r][i]=after[r][rep[orbit[i]]];
                alive+=after[r][i];
                removed+=before[r][i]-after[r][i];
            }
            roots+=after[r][init];
            printf(" %d",alive);
        }
        printf(" roots=%d/%d elapsed=%.3f\n",roots,B,(double)(clock()-start)/CLOCKS_PER_SEC);
        fflush(stdout);
        if(roots!=B)return 2;
        if(!removed)break;
    }
    FILE *O=fopen(argv[1],"wb");ENSURE(O);
    for(int i=0;i<count;i++){
        for(int j=0;j<Q;j++)fprintf(O,"%d ",sides[i].v[j]);
        for(int r=0;r<B;r++){
            for(int j=0;j<count;j++)putc('0'+after[r][i*count+j],O);
            putc(' ',O);
        }
        putc('\n',O);
    }
    ENSURE(!fclose(O));free(rep);
    return 0;
}
