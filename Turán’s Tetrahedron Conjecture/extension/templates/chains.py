from anchor import *
def heavy():
    D={}
    for x,y,z in covers(masks(12,18)):
        a,b=pop(x),pop(y)
        if min(a,b)<5 or max(a,b)>6 or a+b+pop(z)<17:continue
        w=z
        while w:
            if sorted([a,b,pop(w)])==[5,6,6]:
                t=x,y,w
                D[t]=triple(t)
            w=(w-1)&z
    assert len(D)==3834,len(D)
    return {q:v for q,v in D.items() if max(v)>15}
def runs():
    D=heavy()
    for t,v in D.items():print(t,tuple(map(pop,t)),v)
    print(len(D))
if __name__=='__main__':runs()
