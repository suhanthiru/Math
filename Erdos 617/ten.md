# Four lists of at least ten, with cuts bounded by the sum of the sizes

This sharpens [the four-list test](four-lists.md) in the case needed when the four private cliques have size $r-1$.

**Lemma.** Let four disjoint lists have integer sizes at least 10. Suppose the number of edges between any two lists of sizes $a,b$ is at most $a+b$. Then there is an independent choice of one member from each list.

Write the sizes in decreasing order. If at most one has size 10, the cut densities are all at most $21/110$. The first proof of [the four-list test](four-lists.md) works with $c=21/110$, since
$1-6c+4c^2=4/12100>0$ and $1-3c>c$.
If two lists have size at least 12, the three products of nonedge densities from the disjoint-pair test sum to at least
$$
                (5/6)(4/5)+2(49/60)^2=2+1/1800.
$$
This forces an independent choice. We are left with sizes $a,b,10,10$, where $b=10$ or $11$.

Fix a member of the first list. Let it forbid $i,j,k$ points of the other three lists respectively. If the remaining three lists admit no independent choice then
$$
                          i/b+(j+k)/10\ge3/5.                 \tag{1}
$$
For $b=10$, equality requires that the three counts be a permutation of $(6,0,0)$. Here is a direct check using [Bondy, Shen, Thomassé and Thomassen, Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf) on the three nonedge densities. The short loop can be run unchanged with Python. All comparisons are over integers.

```python
for b in (10,11):
    for i in range(b+1):
        for j in range(11):
            for k in range(11):
                if 10*i+b*(j+k)>6*b:
                    continue
                x,y,z=b-i,10-j,10-k
                A,B,C=x*y-b-10,x*z-b-10,y*z-20
                if (min(A,B,C)>0 and A*B>20*x*x and
                        A*C>(b+10)*y*y and B*C>(b+10)*z*z):
                    continue
                if i+j+k!=6 or max(i,j,k)!=6 or (b==11 and i):
                    raise ArithmeticError(b,i,j,k)
```

If there is no independent choice, (1) applies to every point of the first list. The average left hand side is at most $3/a+1/b+2/10$, which is strictly below $3/5$ for $a>10$. Hence all four lists have size 10. Each list can now be taken first, and equality is necessary everywhere. Each vertex has exactly six neighbors across the cuts, all in one other list. Each pair of lists has exactly 20 edges. This would require 20 to be a multiple of six, which is impossible.

In the application, when four supports are all light, the four missed lists have pairwise cut bounds $a+b$ by the missing-pair inequality on two private cliques and the visitor. Thus when $W_*\ge10$, a visitor cannot have exactly four such supports.

