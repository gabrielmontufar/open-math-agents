# Erdős 827. Five-set counts for 37 points

Let \(a(Y)\) count the bad four-subsets of a five-set \(Y\). Color the edges of the complete graph on \(Y\) by the radii of their complementary triangles. A bad four-subset corresponds to a vertex with a repeated incident color. Let \(L(Y)\) count unoriented monochromatic paths of length three. The prior bound gives \(L(Y)\le \max(0,a(Y)-1)\).

## Equality when \(a(Y)=5\)

Let the middle edges be the edges serving as the middle of such a path. A monochromatic triangle is ruled out by the chord cap. A color with four incident edges forms a star and has no path of length three. The four-point classification excludes a color of degree three and allows at most one vertex of profile \(2+2\). That profile corresponds to a parallelogram on the other four vertices. The centers of the circles of a monochromatic four-cycle force this profile at the remaining vertex.

With \(a(Y)=5\), \(L(Y)=4\) and no monochromatic four-cycle, the middle-edge graph is a spanning tree. A cycle would have to be monochromatic because every change of color along it uses a different \(2+2\) vertex. Monochromatic cycles of lengths three and five are excluded. Each middle edge counts once.

The spanning tree cannot have a single color. It would be a path, and each endpoint would require another edge of the same color, necessarily closing a cycle. Thus the tree consists of two monochromatic paths meeting at the unique \(2+2\) vertex \(w\). Each endpoint of either path requires an extra edge in its color, and those two edges must end at different vertices of the other path away from \(w\). It follows that each path has exactly two edges. If \(w\) is internal to one path, it is internal to both, since otherwise an extra edge at \(w\) would have nowhere to go. This leaves the star and the spanning path. The exact finite enumeration independently checks these two forest types and the four-cycle type.

Write the four points besides \(w\) as \(\{a,-a,b,-b\}\) after translating the parallelogram center to the origin. Put \(p=|a|^2,\ q=|b|^2,\ s=a\cdot b,\ t=(p-q)/2\) and \(g=\det(a,b)^2>0\). General position gives \(p\ne q\). The colors \(A,B\) of the two pairs represent the radii of the triangles with diagonals \(\{-b,b\}\) and \(\{-a,a\}\), respectively.

### Star

For the star, the prescribed radius \(A\) occurs on the two triangles formed by \(w\) and a pair of opposite sides. The other opposite sides have radius \(B\). Relabel signs so that the first pair of sides is \(\{a,b\},\{-a,-b\}\). The occupied circles through these sides contain \(-b\) and \(b\), respectively, so \(w\) uses their reflected circles by general position. If \(u\) is the center of the occupied circle through \(a,b,-b\), the reflected centers are \(a+b-u\) and its negative. Averaging their two equations for \(w\) gives \(|w|^2=-q-2s\). The two opposite sides of color \(B\) give \(|w|^2=-p+2s\). Their sum contradicts \(p+q>0\).

### Spanning path

In the path case, use the labels so that the added triangles for \(A\) are \(\{w,-b,-a\}\), \(\{w,a,-a\}\), and the added triangles for \(B\) are \(\{w,a,b\}\), \(\{w,b,-b\}\). Let \(u,v\) be the occupied centers of \(\{a,b,-b\}\), \(\{a,-a,b\}\). The two-circle chord identity gives diagonal-circle centers \(d_A=w+b-u\), \(d_B=w-a+v\). These satisfy \(a\cdot d_A=b\cdot d_B=0\), while \(b\cdot u=a\cdot v=0\), \(a\cdot u=t\), \(b\cdot v=-t\).

Set \(F=(p+q)/2+s\). The center equations give \(b\cdot d_A=F\) and \(a\cdot d_B=-F\). Squared-radius equality gives \(|d_A|^2+p=|u|^2+q\), \(|d_B|^2+q=|v|^2+p\). Applying the orthogonality determinant identity to the four centers yields
\[
pF^2-qt^2+(p-q)g=0,\qquad
qF^2-pt^2+(q-p)g=0.
\]
Multiply the first equation by \(q\) and subtract \(p\) times the second. The result \((p-q)(p+q)(t^2+g)=0\) is impossible.

## Global bounds

Let \(Q\) count bad four-sets, \(W=\sum_Y\binom{a(Y)}2\), \(L=\sum_Y L(Y)\), \(\Delta=\sum_Y\max(0,a(Y)-1)\), and \(I\) count monochromatic four-cycle incidences. The classification gives
\[
W+2L\le 4\Delta+2I.
\]
For \(a\le4\), use the prior \(L(Y)\le\max(0,a-1)\). For \(a=5\), the contribution is at most 16 unless there is a four-cycle. Its incidence supplies the two additional units.

In a configuration without a rainbow five, the verified 21-point rectangular-conic result bounds each relevant conic by 20 points. The four vertices of a contributing parallelogram already lie on that conic, so the earlier conic and uniqueness results give \(I\le16P\), where \(P\) counts parallelograms. With the established count identities, the earlier linear bound \(W\ge20Q-116550\) gives
\[
4E\ge402930+52D+80P+536H.
\]

A separate improvement uses the supporting line \(\binom d2\ge 2d-3\) for every nonnegative integer \(d\). If \(d(U)\) counts the bad four-sets containing a triple \(U\), then each pair counted by \(\binom{d(U)}2\) has a unique five-point union. Therefore \(W=\sum_U\binom{d(U)}2\), \(\sum_U d(U)=4Q\), and \(W\ge 8Q-3\binom{37}{3}=8Q-23310\). Also \(2W\le5\Delta\) pointwise.

Use \(T=Q+P+5H\), \(2T+D=22644\), \(E+33Q=435897+\Delta\), \(4T+2E\le S\), and \(S+18D\le803862\), with the definitions of the tracked reduction. Here \(H\) counts orthocentric four-sets and \(E\) counts five-sets with no bad four-subset. The inequality \(4T+2E\le S\) holds under the assumption of no rainbow five, since collisions covering a clean five-set share exactly one vertex and each contributes two to \(S\). This gives
\[
10S\ge 2236428+278D+596P+2980H,\qquad
458D+596P+2980H\le5802192.
\]
In the branch \(P\ge154\) this yields \(D\le12468\). The geometric contradiction for the full 37-point statement remains open.

## The high-parallelogram boundary

Suppose \(D=12468\) and \(P\ge154\). The weighted bound forces \(P=154\), \(H=0\), \(T=5088\) and \(Q=4934\). The count identities give \(16162\le W\le16170\), \(5\Delta-2W\le16\), and \(S\le4T+2E+6\). Thus at most five five-sets have \(2\le a(Y)\le4\). Each such set contributes at least three to \(5\Delta-2W\). Also at most three equal-radius triangle pairs sharing exactly one vertex have nonclean union. Each clean five-set already needs one such pair, and the number of these pairs in all five-sets is \((S-4T)/2\).

There are at least 4180 triples with bad-four degree three. Indeed \(\sum_U(d(U)-2)=4196\), and the supporting-line excess is \(W-16162\le8\). For \(d\ge4\), \(d-2\le2(\binom d2-2d+3)\), and terms with \(d<2\) are nonpositive. For a degree-three triple \(U\), let \(C=U\cup N(U)\), where \(N(U)\) are the three points that extend \(U\) to bad four-sets. A given partial five-set is contained in \(C\) for at most \(\binom53+32\binom52=330\) choices of \(U\). Among the at least 4180 triples, at most 1650 are therefore affected by a partial five-set.

For an unaffected \(U\), all four-subsets of \(C\) are bad. Each five-set consisting of \(U\) and two neighbors has at least two bad four-subsets and is complete. The other five-sets consist of two points of \(U\) and three neighbors. They have at least three bad four-subsets from the previous step and are complete as well.

For one radius on \(C\), form a graph on its triangles by joining pairs that share an edge. The graph is triangle-free. Three pairwise adjacent triangles would share a fixed edge, violating the chord cap, or lie in the same orthocentric four-set, contradicting \(H=0\). Any distinct vertices at distance two in this graph are triangles that share exactly one vertex. If \(G\) is any triangle-free graph with \(e\) edges, \(n\) vertices, and \(k\) unordered distance-two pairs, then \(e\le n/2+k\). For each nonisolated vertex \(v\), each vertex at distance two is reached through at most \(\deg v\) neighbors, so
\[
k_2(v)\ \ge\ \frac{\sum_{w\sim v}(\deg w-1)}{\deg v}.
\]
Summing and applying \(x/y+y/x\ge2\) on each edge gives \(2k\ge2e-n\).

Summing over radii on \(C\), the 20 triangles account for at least 15 shared-edge pairs since all four-subsets are bad. The inequality forces at least five pairs sharing exactly one vertex. Their five-point unions are all nonclean, contradicting the upper bound of three. Hence \(D=12468\) is excluded. Since \(D=22644-2T\) is even, the branch \(P\ge154\) satisfies \(D\le12466\).
