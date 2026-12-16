
Vertices of the Subtour Polytope
William Cook, Stefan Hougardy, and Moritz Petrich, March 2026 
(n=15 updated June 2026, n=16 updated September 2026).

Let S^n denote the polytope associated with the subtour relaxation of the symmetric traveling salesman problem 
for a complete graph on n nodes. 

The files vertices[n].txt contain one representative from each isomorphism class of vertices of S^n for 
6 <= n <= 16, where two vertices are considered isomorphic if their weighted support graphs are isomorphic. 
Note that for 3 <= n <= 5, every vertex of S^n is the incidence vector of a traveling salesman tour. The files 
half_integral_vertices[n].txt contain one representative from each isomorphism class of half-integral vertices 
of S^n for 6 <= n <= 18, where a vertex is called half-integral if every coordinate belongs to {0,1/2,1}. In 
each file, we include the representative corresponding to a traveling salesman tour. 


The following table gives the number of isomorphism classes of vertices and half-integral vertices for each 
value of n:

 n     all vertices   half-integral vertices 
 6              2                   2 
 7              3                   3 
 8             13                  12
 9             56                  42 
10            462                 208 
11          4,973               1,023
12         68,342               5,638 
13      1,050,837              31,692 
14     17,672,908             185,644 
15    319,185,400           1,109,906 
16  6,165,914,700           6,780,557 
17                         42,134,667 
18                        266,146,869

(An earlier version of half_integral_vertices17.txt omitted four vertices; these are included in the current
version.)

All data files contain comment lines starting with "c". Every non-comment line corresponds to one vertex. For
files vertices[n].txt with n <= 15 and half_integral_vertices[n].txt with n <= 16, Boyd's format is used (see
https://www.site.uottawa.ca/~sylvia/subtourvertices/index.htm). It is defined as follows: Let the nodes of the
complete graph K_n be labeled 1, 2, 3, ..., n.  In these files, each non-comment line of text represents a
vertex x of S^n, where the values of x_e for all edges e of the complete graph K_n are listed in the edge 
order 1-2, 1-3, ..., 1-n, 2-3, ..., 2-n, ..., (n-1)-n.

For vertices16.txt, half_integral_vertices17.txt, and half_integral_vertices18.txt the following new, more
compact format is used: For each vertex, all edge values are scaled to integers by multiplying by their least
common denominator D. The value of D need not be stored explicitly, since it can be recovered as half the
weighted degree of any node. An integer weight w in {1,...,48} is represented by the ASCII character with code
48+w. All scaled edge weights occurring in our data files are at most 48. For each positive integer weight w,
in decreasing order of w, the character encoding w is written first, followed by all edges of weight w in
lexicographic order. Edges of weight 0 are omitted. Vertex 1 is encoded by "a" (ASCII 97), vertex 2 by "b", 
and so on. An edge is encoded by concatenating the characters corresponding to its two endpoints. The two
vertices for n=6 in vertices6.txt would be encoded in the new format as follows: 
1abacbecfdedf
2adbfce1abacbcdedfef
The first line encodes a 6-cycle whose six edges all have value 1. The second line encodes the envelope graph
on six vertices. The six edges in the two triangles have value 1/2; each of the other three edges has value 1.
After scaling by the common denominator 2, these are encoded by the integer weights 1 and 2, respectively.

The files vertices[n].7z for 13 <= n <= 16 are 7-Zip-compressed versions of the files vertices[n].txt. The
files half_integral_vertices[n].7z for 15 <= n <= 18 are 7-Zip-compressed versions of the files
half_integral_vertices[n].txt. Due to file size limitations, the 7z archive vertices16.7z has been split into
seven parts: vertices16.7z.001 ... vertices16.7z.007. To extract the original file, make sure all seven parts
are in the same directory, then run: 7z x vertices16.7z.001 .
7-Zip can be downloaded here: https://7-zip.org/download.html

