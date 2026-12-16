"""Round dual matrices to explicit integer factors. Follow by certify.py."""
from small import *
import json
def go(mode,method):
    name='small-'+mode+'-'+method
    data=np.load(name+'.npz');zz=data['z']
    hosts,tags,ids,markers,at,stat,trip,sqmiss,non,blocks=layout(mode)
    assert np.array_equal(np.asarray(hosts),data['hosts'])
    p=1+len(hosts)
    k=len(markers)
    val=zz[p:p+k]-zz[p+k:p+2*k]
    p+=2*k
    log('stationary dual',min(val),max(val),'excess',min(at@val)/120,'negative',max(at@zz[p-k:p])/120)
    U=10**11;S=10**9
    # PSD arrays are counts on S_5. The verifier averages all 120 slots.
    S0=S
    output={'mode':mode,'objective':method,'weight_scale':U,'factor_scale':S,
            'weights':{str(j):[int(round(U*y)),int(round(U*z))] for j,y,z in zip(markers,zz[p-2*k:p-k],zz[p-k:p])},'blocks':[]}
    y=data['x']
    q=np.zeros(len(tags));z=np.zeros_like(q)
    for j,num in enumerate(tags):
        g=graph(5,num)
        q[j]=sum(g[i][k]==0 and g[i][l]==0 and g[k][l]!=0 for i,k,l in permutations(range(5),3))/60
        z[j]=sum(g[i][k]==g[i][l]==1 for i,k,l in permutations(range(5),3))/60
    var=z[ids]-(1-non[ids]/120)/3+1/9
    log('statistics',non[ids]@y/120,q[ids]@y,var@y)
    for (k,root),(f,V) in blocks.items():
        d=len(f);j,i=np.tril_indices(d)
        M=np.zeros((d,d))
        M[j,i]=M[i,j]=zz[p:p+len(i)]/np.where(i==j,1,np.sqrt(2))
        p+=len(j)
        t,v=np.linalg.eigh(M)
        assert t.min()>-1e-5
        R=np.rint(v*(S0*np.sqrt(12*np.maximum(t,0)))).astype('i8')
        output['blocks'].append([k,root,f,R.tolist()])
    assert p==len(zz)
    Path(name+'.json').write_text(json.dumps(output,separators=(',',':')))
if __name__=='__main__':go(*sys.argv[1:])
