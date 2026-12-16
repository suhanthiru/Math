# A linear rule for choosing the heavy rows

**Research draft, 15 December 2026.** This is a proposed improvement to the [short-list proof](focused.md), giving Erdős 617 for every integer $r\ge1000$. Use that proof with the following changes. Its equations (1) through (12) are referenced by their original numbers. The new arithmetic check is [linear.py](linear.py). It requires the [contact bound](contacts.md) and both partition certificates, [deletion.py](deletion.py) and [sharper.py](sharper.py). The last certificate concerns [an improvement in the cost of a partition](sharper.md).

## 1. Choosing the exceptional indices

Keep the [full-row reduction](peeling.md), the normalized masses and the notation of Section 1 of the short-list proof, with $R=1/1000$. In particular the deficits satisfy $d_1+d_2>0.30$, and the total mass of doubles is at most one. There are at least three pivots. We do not need the local theorem for this version.

Start with indices 1 and 2 heavy. Set
$$
                         a=0.083,\qquad w=0.236 .
$$
For each light index $i$, let $m_i^\circ$ be the mass of doubles supported on $i$ and a heavy index, recalculated at the current step. Move $i$ to the heavy indices whenever
$$
                         d_i/a+m_i^\circ/w>1 .              \tag{L1}
$$
This charges both the deficit and the newly internal doubles to the move. No deficit is charged twice. The newly internal doubles are disjoint between moves. If $g$ moves occur and the sum of the remaining light deficits is $D_L$, the mass of doubles on heavy pairs is at least
$$
                w\,\max(0,g-(0.70-D_L)/a).
$$
Thus $g\le12$, since $13>0.70/a+1/w$. Write $h=2+g$. Take $A_L\le D_L\le A$ in one of the 70 intervals of length $0.01$ from zero to $0.70$. Use the lower bound $p_0=w\max(0,g-(0.70-A_L)/a)$, rounded down. Skip a case if this exceeds one.

Use the triple $(\sigma,\beta,V)$ from `settings` in the program for this $h,A$. The five choices in thousandths are
$$
  (210,380,85),\ (215,290,92),\ (235,280,130),\
  (225,290,110),\ (230,290,150).
$$
The program may choose different triples for different cases because the split into cases uses only the starting graph and the rule (L1).

Keep the assignments, trigger lists and extra moves of Section 1. At termination, for each light index,
$$
             d_i\le a,\qquad m_i\le m_i^\circ\le w(1-d_i/a).       \tag{L2}
$$

## 2. The light rows

The proof of (2) and the definition of $P=P(V)$ are unchanged. Just before a last extra move, a violating subset has list union of mass $l$ and its mass exceeds $\beta l$. In particular $V<l<w/\beta$. Use (2) with a subset of mass in $(\beta l,\beta l+\rho]$ and now use $d_i\le a(1-\beta l/w)$ by (L2). This gives
$$
                 \beta l(1-R+a/w-(1+\beta/2)l)<a .
$$
For the new $L$ in the program the left side is at least $a$ at both $L$ and $w/\beta$. Thus $l<L$. The interpolation with $P_2=P(L)$ and estimates (3) and (4) apply as before. Use 2,048 subintervals when checking $\eta$.

In (5) one can now take
$$
             J_0=1-\max(x,w/2)-R/2,\qquad x=(1+\eta)a .
$$
Indeed, in the difference of the two values of $F$ in that proof, the term to subtract from $1-V-\rho/2$ is $(x_i+t+Pd_i)/2$. This is at most $P d_i+m_i/2\le\max(x,w/2)$ by (L2). The other cases of the proof of (5) still apply.

Keep the rest of Section 2. Thus on any interval $[u,v]$ for the deviation $z$ of $Y$, we have
$$
 \begin{gathered}
  \sum d_i\le A_+,\qquad \sum m_i\le W_0,\qquad
  \sum H_i\le H,\qquad \sum(Pd_i-x_i)\le H ,\\
  \sum p_i\le p,\qquad \sum d_i p_i\le q ,
 \end{gathered}
$$
with the same formulas as (6) and its preceding displays, including the new choices of $J_0,p_0$.

## 3. The repair cost

In (7) use the smaller upper bound
$$
       q_0=\min\left(q,\frac{Z D}{(Z+D)(1-a)}\right),
       \qquad Z=aW_0,\quad D=w A_+ ,
$$
with the fraction zero if $Z+D=0$. These letters $Z,D$ are local to this formula. Indeed (L2) gives
$$
             d_i m_i\le \lambda^2 a m_i+(1-\lambda)^2 w d_i
                      \qquad(0\le\lambda\le1).
$$
After division by $aw$, put $x'=d_i/a,\ y'=m_i/w$. The right side after division has minimum $x'y'/(x'+y')$ when $x'+y'>0$, which dominates $x'y'$. Sum first, minimize in $\lambda$ afterwards, and divide by $1-a$ to bound $\sum d_i m_i/(1-d_i)$. This is the required step in (7).

In (8) keep the full negative term $-\rho\sum\pi_i^2/2$ implicit in
$\rho[\binom l2+\sum\pi_i(1-\pi_i)/2]$. The $h$ heavy parts alone contribute $h s^2$ to $\sum\pi_i^2$ in (9), so now use
$$
                         K_{\rm new}(t,s)=K(t,s)-Rhs/2 .
$$
Here we first retain the subtraction inside the coefficient of $\rho$. The remaining coefficient of the square term is nonnegative, permitting the upper bound $R$ for $\rho$. Apply this improvement in all uses of (9), including $K_1,K_2,K_{1/\beta}$, and keep $K_0$ unchanged. Use only $s$ with $sh\ge1$. In applying the deletion lemma, allow the [additional table entries](sharper.md). The estimates $M,B$ for the partition of $Y$ otherwise follow the same formulas as in the short-list proof.

## 4. Credits and loads

Apply the same removal procedure as in Section 4. The light-row discounts can be taken smaller. With $\chi\ge1/(2\sigma)-1$ chosen by the program, set
$$
 b_0=1-\eta/\chi,\qquad h_i=\min(H_i,b_0 d_i),\qquad
 \xi_i=R+\eta d_i+\chi h_i .
$$
Here $0<b_0<1$. We have $\xi_i=R+\min(\chi d_i,\eta d_i+\chi H_i)$, so the proof of the row inequality still applies by (4) and $H_i\le d_i-2\sigma x_i$. For uniform estimates on this interval put
$$
 A_0=\min(a,A_+),\qquad x_0=(1+\eta)A_0,\qquad
 \xi=R+\chi A_0,\qquad H_*=\min(H,b_0 A_0).
$$
Thus $d_i\le A_0,\ h_i\le H_*,\ \xi_i\le\xi,\ x_i+H_i\le x_0$.

As in Section 5, prescribe $j=1$ or $2$ vertices and distinguish the affected light pivots from the ordinary ones. For ordinary rows set
$$
 \begin{aligned}
 J_b&=1-(w+R)/2-j(R+\sigma),&
 c&=1+(j+1)\eta-w/(2a),& c_1&=j\chi-1,\\
 C&=(c+c_1 b_0)_+,&
 J_i&=J_b-(c d_i+c_1 h_i)_+,\\
 J_r&=J_b-c_+ A_0,&
 J&=\max(J_r-c_1 H_*,\,J_b-C A_0).
 \end{aligned}                                                   \tag{L3}
$$
These formulas give $J_b\ge J_i\ge J>0$. Indeed $c_1\ge0$, and $h_i\le b_0 d_i$. By (4) we have $x_i\le(1+\eta)d_i-h_i$. Substituting (L2) and the new discount gives
$$
                 1-x_i-(m_i+\rho)/2-j(\xi_i+\sigma)\ge J_i .
$$
Consequently (10) gives the same bound on the loss at load $f_i=m_i/J_i$. Use
$$
              r_*=\min(w/J_b,W_0/J),\qquad
              m(X)=\min(W_0,(H-X)/J),\qquad m_*=m(0)
$$
where $X$ is the largest $h_i$ on an affected row, or zero if none. The code checks $Ca\le J_b$ and $w\le J_b$. Thus $J_i\ge J_b(1-d_i/a)$ and hence $f_i\le w/J_b$ by (L2), including the case $d_i=a$ where $m_i=0$. Also $f_i\le W_0/J$. This proves $f_i\le r_*\le1$. The total loss estimates following (10) remain valid.

For ordinary indices we use
$$
 \begin{aligned}
 P_j&=\min\left(\frac{W_0}{J},\
        \frac{W_0+c_1 r_* H}{J_r},\
        \frac{W_0+C r_* A_+}{J_b}\right),\\
 \sum f_i&\le P_j,\qquad
 \sum d_i f_i\le\min(aP_j,r_*(A_+-D_a)).
 \end{aligned}                                                     \tag{L4}
$$
Here $D_a$ denotes the sum of the deficits of the affected pivots. The first bound follows by summing $m_i=J_i f_i$, using $J_i\ge J,\ J_i\ge J_r-c_1h_i,\ J_i\ge J_b-Cd_i$ in turn. The other follows by bounding $d_i$ or $f_i$. As before, allow ordinary loads to be increased with total increase at most $e$, and add $e,ae$ respectively to the bounds in (L4).

## 5. A more precise edge estimate

Use exactly the sampling and conflict count of Section 5 with the following replacement for (11). Define
$$
 \begin{aligned}
  L&=t(h+P_j+e)+j,&
  D_{\max}&=\min(ja,A_+),\\
  Q&=a(P_j+e)-u,& Q'&=r_* A_++ae-u,\\
  \Phi_j(c,b)&=\max_{0\le d\le D_{\max}}\big((c+bd)_+^2-d^2/j\big),\\
  \mathcal T_j(t,e)&=M+
     \frac{R(L^2-h t^2-j)+
       \min\{\Phi_j(tQ,1),\Phi_j(tQ',1-tr_*)\}}{2t}
        +R v_++R(1-ht)_+ Q_+ .
 \end{aligned}                                                     \tag{L5}
$$
The letter $L$ here is local to the sampling bound. We use $0<t\le1$ and no longer require $ht\ge1$ in the extension test.

To verify (L5), let $j'\le j$ pivots be affected. In (8) the quantity $l^2-\sum\pi_i^2$ is at most $L^2-ht^2-j$, since $l\le t(h+P_j+e)+j'$, $\sum\pi_i^2\ge ht^2+j'$, and adding one to the integer $j'$ cannot reduce the resulting upper bound. For the signed deviation variable $b$ of (8), put $d=D_a$, so $0\le d\le D_{\max}$. Then (L4) gives both
$$
             -b\le tQ+d,\qquad -b\le tQ'+(1-tr_*)d .
$$
The affected cliques alone contribute at least $d^2/j$ to $\sum(\pi_i\delta_i)^2$. This justifies the two bounds with $\Phi_j$ after dividing by $2t$. For $l<1$, when $b\ge0$ we may still discard $\rho(l-1)b+b^2/2-G b_+$, since $b\le1$. If $l<1$ and $b<0$, no pivot is affected, so $-b\le tQ$ and $\rho(l-1)b/t\le R(1-ht)_+Q_+$. This proves the last correction term and (L5).

For the pair test it matters that an upper bound before taking the minimum in (L5) can be interpolated in $t$. For a fixed possible $d$, use the smaller of the two upper bounds on $-b$ **before** squaring. Since $t>0$, their minimum is affine in $t$, of the form $t z'+d$ for a constant $z'$. Use the slightly enlarged expression
$$
               \big[(tz'+d)_+^2-d^2/j\big]_+/t.
$$
This does not change either maximum since $d=0$ is allowed. On the positive part this expression is convex in $t$, since after expansion the coefficient of $1/t$ is $d^2(1-1/j)\ge0$. For $z'<0$ it decreases to zero at the cutoff (if it has a positive part), and is zero thereafter. For $z'\ge0$ the expansion applies throughout. This proves convexity including the cutoff. The other terms of (L5) are convex in $t$ as well. Thus for each fixed $d$ use convex interpolation between the tested endpoints. At those endpoints the two separate maxima and then their minimum in (L5) dominate the expression for any such $d$. No convexity of the minimum of two arbitrary convex functions is needed.

## 6. Product tests and rounding

Use the tests of Section 6 of the short-list proof with $\mathcal T_j$ from (L5) and the updated quantities above. For the light list and credit estimates there, replace $a,x$ by $A_0,x_0$, using
$$
                b_{\max}=\max(V+x_0,P_2 A_0+(1-\beta)L+R),
$$
where $L$ is once again the root bound from Section 2. This is valid by (3) and $d_i\le A_0$. The proof that only a heavy–light double can be a single prescribed point in a light row still uses $x+a+R\le\sigma$ with the original $x,a$, since light–light doubles were assigned with the original threshold.

For the protected list use $t\kappa\min(w,W_0)\le1$ and
$$
                      e=(\kappa-1/J_b)_+\min(u',W_0).
$$
Indeed $m_i\le\min(w,W_0)$ and $f_i\ge m_i/J_b$. No other changes to the product proofs are required.

All estimates are checked in integer arithmetic with scale $600\,000\,000\,000$, as in [focused.py](focused.py). The auxiliary bounds in (L3) are rounded outwards. In particular the code uses an upper bound for $b_0$ to cap $H_*$ and to bound $C$, keeping the stated real $h_i$ in the proof. The discount bound is $\xi_i\le R+\eta A_0+\chi h_i$ and also $\xi_i\le \xi$. The code may test slightly beyond the real possible maximum $X$. The function $\Phi_j(c,b)$ has $b\ge0$ and is nondecreasing in both inputs. Test the endpoints and the stationary point $jbc/(1-jb^2)$ if $jb^2<1$ and the point lies inside the interval. If $jb^2<1,\ c<0$, its maximum is zero. This explains the function `penalty` in the program.

Run the following standard-library checks from this directory.

```text
python -B contacts.py
python -B deletion.py
python -B sharper.py
python -B linear.py
```

