# Proofs and constructions

Graphs are finite, undirected and simple. A leaf has degree one. An independent dominating set is an independent set meeting or neighboring every vertex. A total dominating set must neighbor every vertex, including its own members.

## 157 · Leaves of a spanning tree

Choose any root and let the outermost distance layer contain $m$ edges with $k$ distinct endpoints. A breadth-first spanning tree gives each nonroot vertex a parent one level closer to the root. Each of the $k$ endpoints is a tree leaf. In the original graph it has both a parent and a neighbor in its own layer, hence has degree at least two. Original degree-one vertices also remain leaves. This gives at least $f_1+k$ leaves. The simple graph on the endpoints satisfies $2m\le k(k-1)$. Consequently the leaf count is at least $f_1+\sqrt{2m}$, strictly greater when $m>0$. A center maximizing $m$ gives the published bound. When $m=0$ the pendant vertices suffice.

The integer bound is attained on an infinite family. Take a universal hub, a clique of $k\ge2$ neighbors, and $p$ additional pendant neighbors. The maximum number of leaves is $p+k$, the number of pendant vertices is $p$, and the maximum outer-layer edge count over centers is $k(k-1)/2$. These identities are checked in `Sharpness.example_counts`.

## 138 · A tree with two forks

Take the path $0,1,\ldots,14$. Attach leaves 15 and 16 to 0, and leaves 17 and 18 to 14. Its unique maximum independent set consists of all four leaves and the seven odd spine vertices. Neither endpoint can occur in a maximum set, since replacing an endpoint with both adjacent leaves increases its size. The remaining 13-vertex path has a unique independent set of size seven. Lean also checks uniqueness by constructing, for each member of the proposed set, an eleven-clique partition in which that vertex occupies a singleton cell.

Only 1 and 13 have maximum degree in the square graph. Their distance is six in the square and twelve in the original tree. Any induced path misses at least one vertex from each of the disjoint four-vertex forks, since a path cannot contain a vertex together with three of its neighbors. Its order is therefore at most 17. The path from 15 along the entire spine to 17 attains this bound. The conjecture demands at least $(2+1)6=18$, even using the smaller distance. The formal proof certifies both distance metrics by checking descent and edge inequalities for every vertex pair.

## 161 · Local independence in the complement

Fix a vertex $v$. An independent set $K$ in its complement neighborhood is a clique in $G$ and omits $v$. If $K$ is nonempty, connectedness gives an edge from some $x\in K$ to a vertex outside $K$. The other $|K|-1$ clique vertices are also neighbors of $x$, so $\deg_G(x)\ge |K|$.

A breadth-first tree rooted at $x$ retains all edges incident to $x$. In a tree, the degree of any vertex is at most the number of leaves. To see this, each component after deleting the vertex has a leaf of the original tree, by taking a vertex farthest from the deleted vertex. The Lean proof uses the equivalent degree-sum inequality. Taking the maximum over $K$ and $v$ gives the conjecture. The empty set case holds even on a single vertex.

## 162 · Simplicial vertices

If the minimum degree is at least two, the floor factor vanishes. Otherwise root a breadth-first spanning tree at a pendant $c$. A nonroot internal vertex has a parent and a child. Their levels differ by two, so they are nonadjacent in the original graph. Therefore every vertex whose neighborhood is a clique is a leaf of the tree, including the pendant root. The pendant has local independence one. Any vertex minimizing local independence has no two nonadjacent neighbors and hence is among these leaves. This proves the frequency bound on the domain where the reciprocal of the minimum degree is defined.

## 169 · The spread of the even-distance counts

For each root, keep only edges between vertices of opposite distance parity. These edges contain a spanning tree, since each nonroot vertex has a neighbor one level closer to the root. For either parity class $S$ in that tree, the sum of degrees over $S$ is $n-1$. If the tree has $L$ leaves and $n\ge2$, this sum is at least $2|S|-L$. Write $L_s$ for the maximum over all spanning trees. Apply $2|S|+1\le n+L_s$ to the even class of one root and the odd class of another. Adding yields $1+e(a)-e(b)\le L_s$. Choosing the maximizing and minimizing roots proves the nontrivial case.

If the catalogue's unrestricted wording includes the one-vertex graph, the maximum and minimum even counts coincide and its only spanning tree has zero degree-one vertices. The displayed bound then reads $1\le0$. Lean checks both statements.

## 310 · A charge on breadth-first levels

Fix a root $c$ and let $I$ consist of the nonroot vertices that are parents in a breadth-first tree. For each $x\in I$ choose one child $q(x)$. Children chosen by different parents are distinct. A parent at depth one pays one unit from its own distance and two units from its chosen child. A deeper parent receives all three units from its chosen child, whose depth is at least three. All payments fit in their vertices' distances, so $3|I|\le\sum_v d(c,v)$.

When $I$ is nonempty, $I\cup\{c\}$ totally dominates. Every nonroot vertex is adjacent to its parent, and a nearest member of $I$ is adjacent to $c$. If $I$ is empty, $c$ is universal and any edge incident to it is a total dominating set. These cases give $\gamma_t\le1+\lceil\sum_v d(c,v)/3\rceil$ at every root of a connected graph with at least two vertices. Minimizing over $c$ gives #310.

## 320 · Equality forces a universal vertex and a pendant

Let $e(a)$ count vertices at even distance from $a$ and $t(b)$ sum distances from $b$. For $n>1$, connectedness gives $t(b)\ge n-1$. Also $e(a)+\deg(a)\le n$ because each neighbor lies at distance one. Thus $t(b)\le e(a)$ forces $t(b)=n-1$ and $\deg(a)=1$. In particular $b$ is universal. When $a\ne b$, the pendant forces $b$ into every total dominating set. If $a=b$, the graph has two vertices and the same conclusion holds. Any total dominating set containing $b$ contains a two-vertex total dominating subset consisting of $b$ and one of its neighbors. Hence all inclusion-minimal total dominating sets have cardinality two.

## 321 · An order bound and a finite proof

Let $d>0$ be the diameter, choose diametral endpoints $a,b$, and let $t(v)$ be the transmission. For each $x$, $d\le d(a,x)+d(x,b)$. Summing gives $nd\le t(a)+t(b)$. The hypothesis implies $t(v)\le3\operatorname{ecc}_{\rm avg}\le3d$ for every $v$. Therefore $n\le6$.

On two through five vertices the certificate enumerates every possible edge bitmask and verifies an isomorphism to its representative. For six vertices, deleting one vertex leaves one of the 34 five-vertex representatives up to isomorphism. Reattaching it to each of the 32 possible neighbor sets covers all six-vertex graphs. Lean proves this reduction for arbitrary graphs. Each checked case supplies one of three independently checkable facts.

- A nonempty proper vertex set has no edge to its complement.
- A distance table gives a vertex whose transmission violates the hypothesis. Zero diagonal, descent to every target, and a one-step triangle inequality certify that the table equals graph distance.
- A number $k$ bounds the size of every total dominating set from below, and every larger total dominating set admits a single-vertex deletion preserving total domination.

These alternatives prove the implication on every finite simple connected graph of order greater than one.

## 326 · The graph is a triangle

Let $A$ be the edges with both endpoints of degree two, and let $m$ be the matching number of the whole graph. Each edge of $A$ meets at most three edges of $A$, counting itself. Extend any starting matching $F_0$ in $A$ to an inclusion-maximal matching $F$ in $A$. Every edge of $A$ meets $F$. Under $|A|\ge3m$, all three inequalities in $|A|\le3|F|\le3m\le|A|$ are equalities. Each matched edge therefore meets exactly three edges of $A$, and different matched edges meet disjoint collections of edges of $A$.

Choose $xy\in A$. Write $z,w$ for the other neighbors of $x,y$ respectively. Starting with $xy$ forces both $xz$ and $yw$ to belong to $A$. If $z\ne w$, start instead with the disjoint edges $xz,yw$. Both meet $xy$, contradicting the disjointness just proved. Thus $z=w$, and all three vertices of this triangle have degree two. Connectedness forces the whole graph to be the triangle. Its inclusion-minimal total dominating sets are its pairs.

## 422a and 422c · Two independent-domination conjectures

Take seven independent points indexed by $\mathbb Z/7$. The seven lines are translates of $\{0,1,3\}$. Add two disjoint 28-cliques without edges between them. In each clique make four vertices of each line label. Join a point to a clique vertex exactly when the point is absent from its line.

A point has degree 32. A clique vertex has degree 31. The seven points are simultaneously all maximum-degree vertices and all vertices of degree greater than $63/2$. Deleting them leaves two disjoint cliques, with independence number two. They themselves induce an edgeless graph, so both proposed correction terms vanish.

Every independent pair extends. Two points admit another point. A point and a clique vertex admit a second point from that vertex's line. Two independent clique vertices lie on opposite sides, and their lines share a point. Taking opposite-side vertices on two distinct lines and their unique common point gives an independent dominating triple. Thus the independent domination number is exactly three. Each separately numbered conjecture would imply $3\le2$. Both placements of the floor in the paper and in the catalogue yield zero here.

## Reproduction · 328

Add eight pairwise adjacent universal vertices to the five-vertex path $0,1,2,3,4$. In the complement these eight vertices are isolated. The complement of the path has matching number two. The four-clique incidence counts in the original graph are 84 at the two path endpoints, 112 at the three inner path vertices, and 168 at each universal vertex. Thus the maximum occurs eight times and the hypothesis holds with equality, $4\mu(\overline G)=8$.

The set $\{1,2,3\}$ totally dominates. Deleting 1 leaves 0 undominated, deleting 2 leaves 1 undominated, and deleting 3 leaves 4 undominated. No proper subset totally dominates. Two universal vertices also totally dominate. This violates the conclusion. The matching is taken in the complement. The live catalogue credits Ryan Halper with an earlier counterexample on November 20, 2026.

## Reproduction · 426

For any vertex set $S$, let $H=N(S)$ be the union of its open neighborhoods. The set $S\setminus H$ is independent. Extend it to a maximal independent set $I$. If $x\in H\cap I$, it has a neighbor $s\in S$. Independence gives $s\notin I$. Since $S\setminus H\subseteq I$, this neighbor lies in $H\setminus I$. Consequently $H\setminus I$ dominates $G[H]$ and is disjoint from $I$. This gives $i(G)+\gamma(G[H])\le n$. An earlier public worklog already contains the maximum-degree case. This reproduction is excluded from the result count.
