"""Adversarial test after allocating two labels by the current requests."""
from color_probe import *
def generate(mode=0):
    s,k,old,cost,child,ok=terms('union')
    def data(t):
        x,y=sorted(t)
        return set([x*16+y,y*16+x,x*17,y*17])
    for i in range(16):
        for j in range(i,16):
            if np.any(k[i,:2]&k[j,:2]): continue
            ab=np.array(sorted(data((i,j))))
            valid=np.any(ok[:,ab],axis=1)
            for side in range(2):
                if k[i,side]+k[j,side]==0: valid&=s[:,3*side]!=3
            # slot support test
            score=child[:,ab,:].astype(np.int16)
            score[~ok[:,ab]]=100
            out=score.min(1)
            out=np.column_stack([out,score.sum(2).min(1)])
            v=np.flatnonzero(valid)
            if not len(v):continue
            oc=old[v]!=0
            mat=[]
            for side in range(2):
                for u in range(2):
                    q=k[[i,j],side]
                    load=(q==u).sum()
                    mat.append([*map(int,oc[:,side*4+u*2:side*4+u*2+2].sum(1)-load)])
                    mat.append([*map(int,oc[:,side*4+u*2+1]+((q!=u)&(k[[i,j],2+side]!=0)).sum())])
            yield np.column_stack([np.array(mat).T,out[v],v,np.full((len(v),1),16*i+j)])
def run():
    raw=np.vstack(list(generate()))
    a,c=np.unique(raw[:,:11],axis=0,return_index=True);w=raw[c]
    print('size',raw.shape,w.shape)
    n=len(w);p=n+2
    cons=[];eye=np.eye(2,p,k=n)
    for q in range(8):
        cons.append(np.r_[w[:,q],0,0]-(q%2)*eye[q//4])
    e=np.r_[np.ones(n),0,0][None,:]
    sys=(np.array(cons),np.zeros(len(cons)),e,[1])
    s,k,old,*_=terms('union')
    for j in range(3):
        obj=np.r_[w[:,8+j],0,0]
        if j!=1:obj[-2]=-1
        if j!=0:obj[-1]=-1
        x=solve(obj,sys)
        print('VIOLATION',j,x@obj,'budget',x[-2:])
        for i in np.flatnonzero(x[:n]>1e-8):
            r,m=w[i,-2:]
            print(str(Q(float(x[i])).limit_denominator()),'ext',''.join(map(str,old[r])), 'slots',m//16,m%16,'patterns',w[i,:8],'scores',w[i,8:11])
if __name__=='__main__':run()
