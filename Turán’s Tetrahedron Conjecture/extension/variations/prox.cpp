#include "gram.cpp"
// Metric accumulation. Split a block by flag rows. Flattened entries B_H(i,j)
// are sorted by (i, H, j). Only one representative of each orbit i is needed
// since the kernel G of the current factors is symmetrized.
API void scatterK(int n,int m,const int* group,const int* hosts,const int* indptr,
                  const int* idx,const double* data,const double* metric,
                  const double* rowmass,const int* mult,double* K,double *diag){
    for(int e=0;e<m;e++){
        if(!mult[e])continue;
        const double scale=4*rowmass[e]*mult[e];
        int s=group[e],t=group[e+1];
        for(int a=s;a<t;a++){
            int i=hosts[a];
            double* line=K+size_t(i)*n;
            for(int b=s;b<=a;b++){
                double tot=0;
                for(int l=indptr[a];l<indptr[a+1];l++){
                    const double* g=metric+m*idx[l];
                    double v=0;
                    for(int r=indptr[b];r<indptr[b+1];r++)v+=data[r]*g[idx[r]];
                    tot+=data[l]*v;
                }
                line[hosts[b]]+=scale*tot;
                if(a==b)diag[i]+=scale*tot;
            }
        }
    }
}
API void reflection(int n,double *K){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)K[size_t(j)*n+i]=K[size_t(i)*n+j];
}
// Dense matrix of the objective derivative using one low-dimensional
// Gram feature per orbit. This helper is also used for the fast flag score.
API void jacobian(int n,int m,int d,const int* group,const int* hosts,const int* indptr,
                  const int* idx,const double* data,const double* vectors,
                  const double* scale,int dim,double* J){
    int col=0;
    for(int e=0;e<m;e++){
        if(scale[e]==0)continue;
        for(int a=group[e];a<group[e+1];a++){
            auto p=J+size_t(hosts[a])*dim+col*d;
            for(int l=indptr[a];l<indptr[a+1];l++){
                auto v=vectors+size_t(idx[l])*d;
                const double s=scale[e]*data[l];
                for(int k=0;k<d;k++)p[k]+=s*v[k];
            }
        }
        col++;
    }
    assert(dim==col*d);
}
