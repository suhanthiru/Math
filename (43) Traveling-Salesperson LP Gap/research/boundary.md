# Identical edge statistics can hide different tour patterns

When joining two tour samples across a cut, matching the average and double-use rate of each edge need not match the full pattern. Here is a four-city example at exactly the 4/3 budget. It limits a way of joining samples and leaves the metric TSP conjecture open.

Order the edges of K4 as 01, 23, 02, 13, 03, 12. Give them fractional weights (1, 1, 3/8, 3/8, 5/8, 5/8). Each vertex has weighted degree two. Every two-city cut has weight four minus twice the internal edge weight, hence at least two. Complementation handles the remaining cuts.

Each digit below counts copies of one edge. Choose a row, then choose one of its six entries uniformly, counting repeats.

~~~
A   110011 110011 121001 122110 210101 210121
B   110011 110011 120110 121021 210101 212101
~~~

In each row every entry gives a connected multigraph with positive even degrees, hence a closed walk visiting every city. Removing city 0 leaves the others connected. The column sums are (8,8,3,3,5,5), so the means equal 4/3 times the fractional weights. The counts of twos are (2,2,1,0,1,0). These two statistics determine each individual edge distribution because counts lie in {0,1,2}.

Yet only A contains the pattern (1,1,0) on edges 01, 02, 03, once in six draws. Both assign probability 1/6 to (2,0,0). Even knowing that extra probability cannot guarantee a coupling with identical boundary patterns. Other choices of tour distributions or weaker matching conditions remain possible.

Run `python check_boundary.py` for a direct enumeration.
