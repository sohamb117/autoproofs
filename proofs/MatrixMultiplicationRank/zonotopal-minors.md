# Minor identities for the seven remaining fixed lists

All seven lists remaining in the [fixed-factor experiment](fixed-factor-lists.md) satisfy the scalar slice-rank inequality in **every** rational direction. Their target determinant and every target minor admit rational Cauchy–Binet expansions if the coefficients for each minor may be chosen independently.

| Source | Fixed axis | Deleted product | Distinct facets | Facets with equality |
| ---: | ---: | ---: | ---: | ---: |
| 73 | 1 | 5 | 6,244 | 2 |
| 73 | 1 | 21 | 6,464 | 1 |
| 73 | 1 | 22 | 6,464 | 1 |
| 85 | 2 | 19 | 5,267 | 4 |
| 85 | 2 | 20 | 5,267 | 4 |
| 85 | 2 | 22 | 5,313 | 6 |
| 86 | 2 | 0 | 3,845 | 2 |

In each list, the least numbers of active factors at facet normals of matrix ranks 1, 2 and 3 are respectively 4, 7 and 9. The seven arrangements contribute 38,864 facets when counted separately.

## Reduction to the facets

Let the indexed rational list of nonzero linear forms be \(X=(a_i)\), spanning the dual of the nine-dimensional matrix space. Set \(m(H)=\#\{i:a_i(H)\ne0\}\). Let \(P_k(X)\) be the rational span of the products of exactly \(k\) distinct indexed forms. Repeated proportional forms have separate indices. Reorder the rows and columns of the matrix multiplication slice so that \(S(H)\) is three copies of \(H^\mathsf T\).

A fixed-list decomposition gives \(S(H)=B\,\operatorname{diag}(a_i(H))\,C\). Cauchy–Binet places every \(k\)-rowed minor of \(S\) in \(P_k(X)\). For this target, the following statements are equivalent.

1. Every target minor of size \(k\) belongs to \(P_k(X)\), for every \(k\).
2. The target determinant \(\det(H)^3\) belongs to \(P_9(X)\).
3. At each normal \(H\) to a hyperplane spanned by forms of \(X\), we have \(m(H)\ge 3\operatorname{rank}(H)\).
4. The same inequality holds for every rational matrix \(H\).

Indeed, any polynomial in \(P_k(X)\) has degree at most \(m(H)\) on every line \(K+tH\). For \(r=\operatorname{rank}(H)\) one can choose a rational \(K\) for which \(\det(K+tH)\) has degree exactly \(r\). Use rational row and column changes sending \(H\) to \(\operatorname{diag}(I_r,0)\), then choose the complementary identity block for \(K\) in those coordinates. Thus (2) implies (4), which implies (3).

The external zonotopal space theorem of Holtz and Ron identifies the span of all squarefree indexed products with the common kernel of the directional derivatives of orders \(m(H)+1\) at the facet normals \(H\). Because the products are homogeneous, its degree-\(k\) component is precisely \(P_k(X)\). The real-space theorem descends to rational coefficients by Gaussian elimination. In characteristic zero the derivative condition says exactly that every parallel line restriction has degree at most \(m(H)\). For each minor of \(S(K+tH)\), its degree in \(t\) is at most \(\operatorname{rank}S(H)=3\operatorname{rank}(H)\). This follows by multilinearity in the columns, since choosing more columns from the direction matrix gives a vanishing determinant. Hence (3) implies (1). Taking the full determinant gives (2). [Holtz and Ron, *Zonotopal algebra*, Theorem 4.10(5)](https://doi.org/10.1016/j.aim.2011.02.012)

For an actual decomposition, the coefficient of each indexed product is the product of the corresponding minors of the same two matrices \(B,C\). The theorem above leaves those compatibility conditions open. Subsequent matrix-valued probes used compatibility between the two factors and excluded all seven lists. The unrestricted rational rank question remains open. [Fixed-list certificates](matrix-probes.md)

## Exact replay

From this directory, extract the helper sources from the prior reproduction archive, compile the checker, and pass it the flattened Perminov corpus. The indices and result table are built into the checker. Its fraction-free elimination enumerates every independent eight-element subset, canonicalizes the one-dimensional annihilators, and recomputes the span of each zero set before testing the matrix rank. The corpus SHA-256 is recorded in the [fixed-list report](fixed-factor-lists.md). The facet counts were checked by external exact arithmetic. The equivalence uses the published zonotopal theorem.

```sh
mkdir -p /tmp/fixed-list-replay
tar -xf replays/fixed-factor-lists.tar.gz -C /tmp/fixed-list-replay
g++ -O3 -ftrapv -std=c++17 -I/tmp/fixed-list-replay/dyadic zonotopal_facets.cpp -o /tmp/check-facets
/tmp/check-facets /absolute/path/to/all_schemes.txt
```
