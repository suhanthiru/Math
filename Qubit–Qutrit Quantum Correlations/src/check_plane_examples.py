"""Exact inputs for three examples. All decimal output is enclosed by Arb.
Recompute the first example independently by reducing H² on two qubits.
The second and third are NPT examples. Use the full joint matrices for
the primary path. For the rank-four case remove only the known kernel by
the exact isometry before diagonalizing the joint matrix.
"""
from flint import arb, acb, acb_mat, ctx
from interval_gram import contribution, entropy, require

def eye(n):
    return acb_mat([[int(i == j) for j in range(n)] for i in range(n)])

def tensor(a, b):
    n, m = b.nrows(), b.ncols()
    return acb_mat([[a[i//n,j//m]*b[i%n,j%m] for j in range(m*a.ncols())]
                    for i in range(n*a.nrows())])

def adj(m):
    return m.transpose().conjugate()

def from_rows(q):
    return acb_mat([[acb(x) for x in row] for row in q])

def project(v):
    return v*adj(v)

def trace(m):
    return sum(m[i,i].real for i in range(m.nrows()))

def char_entropy(bias):
    return contribution((1+bias)/2)+contribution((1-bias)/2)

def basic(r, U, w):
    A = acb_mat([[sum(r[3*i+k,3*j+k] for k in range(3)) for j in range(2)] for i in range(2)])
    B = acb_mat([[r[i,j]+r[i+3,j+3] for j in range(3)] for i in range(3)])
    sa, sb = entropy(A), entropy(B)
    comp = tensor(eye(2),U) if U is not None else eye(6)
    qmi = sa+sb-entropy(adj(comp)*r*comp)
    require(trace(r).contains(1), 'normalization')
    if U is not None:
        require((adj(U)*U-eye(2)).contains(acb_mat(2,2)), 'isometry')
        require((adj(U)*w).contains(acb_mat(2,1)), 'orthogonal complement')
    def cq(Q):
        W = tensor(eye(2),Q)
        h = adj(W)*r*W
        col = []
        for k in range(3):
            block = acb_mat([[h[3*i+k,3*j+k] for j in range(2)] for i in range(2)])
            p = trace(block)
            require(p>0,'positive columns')
            col.append((p,(block[0,1]+block[1,0]).real/p,
                        (block[0,0]-block[1,1]).real/p,entropy(block/p)))
        return col
    def cb(D):
        O = tensor(D,eye(3))
        u = adj(O)*r*O
        chi = sb
        for k in [0,3]:
            b = acb_mat([[u[i+k,j+k] for j in range(3)] for i in range(3)])
            p = trace(b)
            chi -= p*entropy(b/p)
        return chi
    omega = acb(-1,arb(3).sqrt())/2
    R = acb_mat([[omega**((i*j)%3) for j in range(3)] for i in range(3)])/arb(3).sqrt()
    if w is not None:
        for basis in (eye(3),R):
            z = adj(basis)*w
            require(all(abs(z[j,0])>0 for j in range(3)), 'plane contains a ray')
    Qc, Rc = cq(eye(3)), cq(R)
    def mi(t,k):
        return char_entropy(sum(c[0]*c[k] for c in t))-sum(c[0]*char_entropy(c[k]) for c in t)
    def chi(t):
        return sa-sum(c[0]*c[-1] for c in t)
    q, v = mi(Qc,2), mi(Rc,1)
    for t,k in ((Qc,2),(Rc,1)):
        out = [c[k] for c in t]
        require(min(abs(out[i]-out[j]) for i in range(3) for j in range(i))>0, 'distinct laws')
        print('  biases', *(x.str(16) for x in out))
    F2 = acb_mat([[1,1],[1,-1]])/arb(2).sqrt()
    g = qmi-q-v
    b1 = chi(Qc)+cb(F2)-mi(Qc,1)-q-v
    b2 = chi(Rc)+cb(eye(2))-mi(Rc,2)-q-v
    mu = sum(p*x*z for p,x,z,_ in Qc)
    print('  G, crossed 1, crossed 2, m_Q',*(x.str(21) for x in [g,b1,b2,mu]))
    require(g>0,'strict gap')
    return qmi,q,v,g,b1,b2,mu

def generic(e,a,D,F,U,I,X,Z):
    # Qubit route. The spectrum of 4*rho-I is obtained analytically
    # by squaring. In particular this does not diagonalize the input.
    t = a
    b = 2*arb(2).sqrt()/3
    k = 2*a*a+t*t*(2+e*e)
    h = (4*a*a*t*t*((e+b)**2+(arb(2)/3)**2)+4*t**4*(b+e/3)**2).sqrt()
    require(k>h and k+h<1,'four positive eigenvalues')
    eig = [(1+i*(k+j*h).sqrt())/4 for i in [1,-1] for j in [1,-1]]
    sa = char_entropy(a*arb(2).sqrt())
    sb = arb(2).log()
    info = sa+sb-sum(contribution(s) for s in eig)
    def chi(d):
        return sb-sum((1+i*a)*char_entropy(t*d/(1+i*a))/2 for i in [-1,1])
    def list_stats(cols):
        xmi = zmi = char_entropy(a)
        ca = sa
        for q in cols:
            v = adj(U)*q
            n = trace(project(v))
            x = a+t*trace(adj(v)*F*v)/n
            z = a+t*trace(adj(v)*D*v)/n
            xmi -= n/2*char_entropy(x)
            zmi -= n/2*char_entropy(z)
            ca -= n/2*char_entropy((x*x+z*z).sqrt())
        return xmi,zmi,ca
    Q = list_stats([acb_mat([[int(j==i)] for j in range(3)]) for i in range(3)])
    c = arb(3).sqrt()
    R = list_stats([acb_mat([[1],[acb(-1,i*c)/2],[acb(-1,-i*c)/2]])/c for i in [-1,1]]
                 + [acb_mat([[1],[1],[1]])/c])
    total = Q[1]+R[0]
    return (info,Q[1],R[0],info-total, Q[2]+chi(arb(1))-Q[0]-total,
            R[2]+chi((1+e*e).sqrt())-R[1]-total)

def run(bits):
    ctx.prec=bits
    print('precision',bits,'bits')
    X, Y, Z, I = from_rows([[0,1],[1,0]]), from_rows([[0,-1j],[1j,0]]), from_rows([[1,0],[0,-1]]), eye(2)
    a, e = arb(1)/5, arb(1)/200
    b, c = (1+4*e*e).sqrt(), arb(2).sqrt()
    z = acb(e,e)
    U = acb_mat([[1/b,0],[z/b,1/c],[-z/b,1/c]])
    w = acb_mat([[-2*z.conjugate()],[1],[-1]])
    D, F = Z+e*X, (2*c*X-Z)/3
    J = tensor(I,U)
    m = (tensor(I+a*(Z+X),I)+a*(tensor(Z,D)+tensor(X,F)))/4
    print('generic plane')
    u = basic(J*m*adj(J),U,w)
    v = generic(e,a,D,F,U,I,X,Z)
    require(all(y.overlaps(x) for x,y in zip(u,v)), 'independent path')
    require(u[4]<-arb(12)/10**6 and u[5]<-arb(5)/10**6,'crossed bounds negative')
    require(arb(11999)/10**7<u[3]<arb(12000)/10**7,'gap interval')
    print('NPT plane')
    b, c = arb(14).sqrt(), arb(5).sqrt()
    U = acb_mat([[1/b,2/c],[2/b,-1/c],[acb(0,3)/b,0]])
    J = tensor(I,U)
    w = acb_mat([[3],[6],[-5j]])
    m = (tensor(I+(X+Z)/8,I)+(tensor(X,X)-tensor(Y,Y)+tensor(Z,Z))/2)/4
    npt = basic(J*m*adj(J),U,w)
    print('NPT conditional moment example')
    psi = acb_mat([[1],[0],[0],[0],[1j],[0]])/arb(2).sqrt()
    r = project(psi)/2+tensor((I+(X+Z)/2)/2,(eye(3)+acb_mat([[0,1,0],[1,0,0],[0,0,0]])/8)/3)/2
    mom = basic(r,None,None)
    require(mom[-1].contains(arb(3)/40) and mom[-1]>arb(1)/16,'moment test')
    return u+npt+mom
if __name__=='__main__':
    a,b = run(192),run(320)
    require(all(v.overlaps(w) for v,w in zip(a,b)),'precision mismatch')
    print('VERIFIED enclosed signs, moments and distinctness')
