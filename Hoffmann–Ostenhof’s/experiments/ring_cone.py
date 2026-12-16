"""Exploration only. Necessary Kempe equations on the exterior of a circuit.

Input files come from ring_states.rs. We seek a nonnegative vector
in the kernel of A with positive mass on the extendible states. Minimize
the squared distance from c-A^T u to the negative orthant, with
column scaling. Its positive part at a stationary point is a candidate
primal solution. Numerical residuals alone are never proof certificates.
"""
import numpy as np
import scipy.sparse as sp
import scipy.optimize as opt
import sys,os
from pathlib import Path
from array import array

def read(n):
    filename=f'tmp/ring_{n}.npz'
    if Path(filename).exists():
        u=np.load(filename)
        return (sp.csc_matrix((u['v'],u['i'],u['p']),shape=tuple(u['shape'])),
                u['c'],u['words'])
    I=array('i');P=array('i',[0]);C=[];W=[]
    with open(f'tmp/ring{n}.txt') as f:
        R,t=map(int,next(f).split());assert n==t
        for line in f:
            if line[0]=='x':
                a,b,x,row=line.split(maxsplit=3)
                C.append(float(b));W.append(x)
            else:row=line[1:]
            I.extend(map(int,row.split()));P.append(len(I))
    V=np.ones(len(I));V[:P[len(C)]]=-1
    A=sp.csc_matrix((V,np.asarray(I),np.asarray(P)),shape=(R,len(P)-1))
    A.sum_duplicates()
    c=np.zeros(A.shape[1]);c[:len(C)]=C
    words=np.array(W)
    np.savez(filename,i=A.indices,p=A.indptr,v=A.data,shape=np.array(A.shape),c=c,words=words)
    return A,c,words

def solve(n,iters=1000):
    A,c,W=read(n)
    N=len(W)
    B=A.copy()
    k=np.array(A.sum(axis=0)).ravel()
    k[:N]=1
    # Normalize the total mass of each subcube to one.
    d=np.ones(len(k))/k
    B=(B@sp.diags(d)).tocsc()
    # Weight groups containing many similar columns less than sparse groups.
    h=np.asarray((B[:,N:].power(2)).sum(axis=1)).ravel()
    w=np.asarray(B[:,N:].T@h).ravel()
    d[N:]/=np.sqrt(np.maximum(.01,w))
    B=(A@sp.diags(d)).tocsc()
    R=1/np.sqrt(np.maximum(.01,np.asarray(B.power(2).sum(axis=1)).ravel()))
    T=(sp.diags(R)@B).tocsr()
    print(n,T.shape,T.nnz,flush=True)
    file=f'tmp/exterior_{n}.npy'
    x=np.load(file)/R if Path(file).exists() else np.zeros(A.shape[0])
    steps=0
    def fun(y):
        nonlocal steps
        z=c-T.T@y
        np.maximum(z,0,out=z)
        grad=-(T@z)
        val=z@z/2
        steps+=1
        if steps in (1,5,10,20,50) or steps%100==0:
            print('step',steps,'loss %.6g'%val,'mass %.6g'%sum(z[:N][c[:N]>0]),
                  'sup %.3g'%abs(grad).max(),'active',np.count_nonzero(z),flush=True)
        return val,grad
    sol=opt.minimize(fun,x,method='L-BFGS-B',jac=True,options={'maxiter':iters,'gtol':2e-12,'ftol':1e-16,'maxcor':16})
    y=R*sol.x
    np.save(file,y)
    x=d*np.maximum(0,c-d*(A.T@y))
    print(sol.message,'loss %.8g'%sol.fun,'mass %.8g'%(c@x),
          'max residual %.3g'%abs(A@x).max(),'support',np.count_nonzero(x),flush=True)
    print('ext mass',np.count_nonzero(x[c>0]),'constant',x[0],flush=True)

if __name__=='__main__':
    solve(*map(int,sys.argv[1:]))
