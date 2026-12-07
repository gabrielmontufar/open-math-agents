# Erdős 827. Five-set counts for 37 points

The high-parallelogram branch has \(D\le12462\). The full 37-point assertion remains open.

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
In the branch \(P\ge154\) this yields \(D\le12468\).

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

The same argument sharpens the bound to \(D\le12464\). Here \(P\) is the number of all parallelograms, and the tracked branch requiring 154 parallelograms with a four-cycle apex implies \(P\ge154\).

At \(D=12466\), the weighted bound forces \(H=0\) and \(154\le P\le155\), hence \(4934\le Q\le4935\). The arithmetic gives at most 81 partial five-sets, supporting-line excess at most 122, at least 3952 degree-three triples, and at most 49 single-vertex-overlap equal-radius pairs in nonclean five-sets.

For a degree-three triple \(U\), write \(C=U\cup N(U)\). A partial five-set \(Y\subset C\) containing \(U\) accounts for a pair of bad four-subsets of \(Y\) intersecting in \(U\). A partial \(Y\) with \(a\) bad four-subsets accounts for at most \(\binom a2\) such triples.

Consider the remaining affected triples, for which the three five-sets containing \(U\) are complete. Choose a partial \(Y\subset C\) omitting a point \(x\in U\). With \(B=U\setminus\{x\}\), the three sets obtained by adjoining two points of \(Y\setminus B\) to \(B\) are bad. The pair \(B\) is the intersection of these three bad four-sets, so there are at most \(\binom a3\) choices of \(B\) for this \(Y\). In the graph \(G_B\) on points outside \(B\), join two vertices when together with \(B\) they form a bad four-set. The three points in \(Y\setminus B\) form a triangle, and \(x\) has exactly this triangle as its neighborhood.

If \(m\) vertices have this same neighborhood, every two of them and one of the three neighbors form an induced three-vertex path in \(G_B\). These paths are disjoint as counted across different neighborhoods for the same \(B\). Use \(m\le1+\binom m2\). A partial five-set with \(a\) bad four-subsets contributes exactly \(\binom a2(5-a)\) induced three-vertex paths across the pair graphs, since precisely two of the three omitted vertices must index bad four-subsets. The two kinds of affected triples thus number at most
\[
\sum_{\text{partial }Y}
\left(\binom{a(Y)}2+\binom{a(Y)}3+
      \frac{\binom{a(Y)}2(5-a(Y))}{3}\right)
\ \le\ 12\cdot81=972.
\]
At least 2980 degree-three triples then yield complete six-sets, giving at least 149 such sets.

Each complete six-set requires at least five single-vertex-overlap equal-radius pairs by the triangle-free graph inequality above. A fixed pair of this kind has a five-point union \(Y\). If \(Y\) lies in \(m\) complete six-sets, each of its ten triples has bad-four degree at least \(2+m\). The supporting-line excess therefore is at least \(10\binom m2\), and the bound of 122 forces \(m\le5\). Thus the at most 49 pairs with nonclean union account for at most \(49\cdot5=245\) incidences, whereas the complete six-sets need at least \(149\cdot5=745\). This excludes \(D=12466\) and proves the stated cap by parity. This still leaves the full 37-point assertion open.

## The next even value

At \(D=12464\), the linear bound implies \(154\le P\le157\) and \(H=0\). The preceding arithmetic, taken uniformly over those four choices of \(P\), gives supporting-line excess at most 237, at most 158 partial five-sets, at least 3730 degree-three triples and at most 94 pairs with nonclean union. The same affected-triple bound yields at least \(\lceil(3730-12\cdot158)/20\rceil=92\) complete six-sets. They require at least 460 incidences.

For a complete five-set \(Y\), let \(m(Y)\) be the number of complete six-sets containing it. If \(m(Y)\ge j\), all ten of its triples contribute at least \(\binom j2\) each to the supporting-line excess. Thus \(m\le7\), and each of the thresholds \(m\ge6\) and \(m\ge7\) permits at most one \(Y\): 237 allows at most 15 triples with contribution at least 15, while two distinct five-sets have at least 16 triples between them.

For \(m\ge5\), the excess allows at most 23 triples of contribution at least 10. At most six five-sets can have their triple families inside a pool of 23 triples. To see this, if two five-sets meet in at most two points, they use 20 distinct triples. A third set would need at least seven of its triples already covered, forcing four vertices in each of the two sets, which is impossible. If two five-sets meet in exactly three points, their 19 triples leave room for at most one more five-set. Each further set must contain the shared three points and one point unique to each of the original sets, contributing three distinct triples involving the two new points. Otherwise all pairs of five-sets intersect in four points. Such a family shares a fixed four-set or lies inside a six-set: compare any two and their shared four-set. The first case uses \(4+6f\) triples for \(f\) five-sets, and the second case contains at most six five-sets.

The number of pairs of equal-radius triangles sharing one vertex in any five-set is at most seven. In the complementary edge coloring, each color class has at most four edges by the degree and cycle exclusions. Such a class of \(k\) edges has at most \(k-1\) disjoint edge pairs: the only non-star four-edge cases are a path or a four-cycle, and the smaller cases follow directly. There are at least three colors, so summing over them gives at most \(10-3=7\).

The total number of incidences is then at most \(4\cdot94+7(6+1+1)=432\), using the three thresholds above for multiplicity beyond four. This contradicts 460 and excludes \(D=12464\).

[Lean verification of the geometric identities and numerical lemmas](https://github.com/gabrielmontufar/open-math-agents/actions/runs/47940868331)
