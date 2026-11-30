# A two-probe rank bound independent of coefficient occupancy

Let (Aᵢ,Bᵢ,Cᵢ) be an exact length-r formula over the rationals or complex numbers, with Aᵢ:Y→X, Bᵢ:Z→Y and Cᵢ:X→Z on three-dimensional spaces. Discard zero terms. Two matrices constructed from prescribed pairs of factors obey

    rank D(A,C;η) + rank Z(A,B;θ) ≤ 2r.

The probes η,θ∈Y may be chosen independently. The two ranks are at most 18 and 27. Full ranks certify an ordinary lower bound of 23 for any formula containing the pairs used in both minors, even when the remaining coefficients are arbitrary. A rational example below attains this bound using nine AC pairs and nine AB pairs on disjoint terms. The inequality applies to every exact formula, regardless of the number of coefficient images contained in a line or plane.

## The two matrices

Fix bases. For D, use three symmetric 3×3 matrices Sₖ as 18 scalar unknowns. Write L(C)=Σₖ Sₖ(Cₖ,₋)ᵀ. Place three linear equations per term in D, comprising the coordinates of the wedge product

    (Aᵢη) ∧ L(Cᵢ) = 0.

For Z, use as 27 unknowns the entries of a linear map M:Hom(Z,Y)→X. Its term equations are (Aᵢθ)∧M(Bᵢ)=0. Append the nine scalar equations M(θ⊗z*)=0 for the three coordinate rows z* of Z*. These ensure that M factors through Hom(Z,Y/⟨θ⟩) at a nonzero θ. All matrix entries are homogeneous linear functions of the probe. Scaling individual prescribed factors by nonzero scalars preserves each matrix rank.

## Orthogonality at a common probe

First take η=θ such that vᵢ=Aᵢη is nonzero for every i. Let bᵢ denote Bᵢ projected into Hom(Z,Y/⟨η⟩), a space of dimension six. The coefficient identities give a zero tensor.

    Σᵢ vᵢ ⊗ bᵢ ⊗ Cᵢ = 0.

Indeed the unprojected tensor, in indices (p,y,z,k,l), is ηᵧ δzk δlp. Projection on Y/⟨η⟩ kills its η component.

Use the 2r-dimensional space E=⊕ᵢ X/⟨vᵢ⟩. On the i-th quotient, (s,t)↦det(vᵢ,s,t) is nondegenerate and alternating. Let Φ send an arbitrary 27-parameter linear map L:Hom(X,Z)→X to the classes of L(Cᵢ). Let Ψ send an 18-parameter map M:Hom(Z,Y/⟨η⟩)→X to the classes of M(bᵢ). The zero tensor makes their images orthogonal. Expanding Σᵢdet(vᵢ,L(Cᵢ),M(bᵢ)) contracts it with the coefficients of the two maps. Nondegeneracy gives rank Φ+rank Ψ≤2r. This is the alternating-form argument behind Ivanov's two-conductor inequality. [Ivanov's proof, Section 3](https://github.com/AIV5/mmrank21/blob/bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777/docs/proof-notes/rank21-en.tex)

Every L in ker Φ already has all three symmetric slices required by D. Write L(Cᵢ)=dᵢvᵢ and let Lₚₖₗ be its coefficient of Cₖₗ in output coordinate p. For any y,z,p,q the unprojected tensor identity gives

    ηᵧ Lₚzq = Σᵢ (vᵢ)q (Bᵢ)yz L(Cᵢ)p = ηᵧ Lqzp.

The middle expression is symmetric in p,q since L(Cᵢ)=dᵢvᵢ. Choose a nonzero η coordinate. Thus ker Φ has exactly dimension 18−rank D. Likewise ker Ψ is naturally the kernel of the 27-column matrix Z with its nine quotient constraints, of dimension 27−rank Z. Rank-nullity now reads rank Φ=9+rank D and rank Ψ=rank Z−9. This proves the claimed inequality at each admissible common probe.

Over an infinite field the generic maximum ranks of D and Z occur simultaneously with all vᵢ nonzero. Each maximal minor giving a generic rank is a nonzero polynomial, so a probe can avoid all their zero sets at once. Applying the common-probe inequality there bounds the two generic maxima, and hence also both ranks at arbitrary independent η and θ, including special probes where factors vanish. The same proof applies on each cyclic rotation and to the transposed formula.

In particular, at length at most 22 either every D probe has a nonzero kernel or every Z probe has one. More explicitly, one family has a nonzero polynomial vector in its kernel. If its generic rank is k, take k rows and k columns with a nonzero minor, append one further column, and use the signed k×k minors of the resulting k-by-(k+1) matrix as the kernel vector. The remaining rows annihilate this vector because its enlarged minors vanish identically. The entries have degree at most 17 in the D case or 26 in the Z case. These kernel conditions depend on the prescribed factors. They do not imply that an unrestricted pair of factor lists must give full ranks.

### Every nonzero middle-factor witness is surjective at a generic probe

The branch giving Z imposes more than the vanishing of its maximal minors. For generic η and every nonzero linear functional u on X, the middle factors Bᵢ with uAᵢη≠0 span all of Hom(Z,Y). Indeed, for every subset J whose middle span is proper, choose a nonzero map V:Y→Z annihilating that span under the trace pairing. Exclude the finitely many kernels ker V when choosing η. If the support of uAᵢη lay in such a subset, the algorithm would give zero for the product of the input V with the rank-one first input ηu, even though Vηu≠0.

Suppose M belongs to the Z kernel at this probe. If a nonzero u annihilates its image, write M(Bᵢ)=dᵢAᵢη. For every i with uAᵢη≠0, we have dᵢ=0 and hence M(Bᵢ)=0. Those Bᵢ span their entire space, so M=0. Thus every nonzero Z witness has rank three as a map into X. This gives a further obstruction when the kernel is nonzero but its maps have deficient rank at a probe satisfying the stated genericity condition. The spanning fact is also used in Ivanov's normalization lemma.

## Eighteen prescribed pairs with minimum completion length 23

Use source formula 76eb8a06dc395942156a0624007baca7185e3ebf, cyclically rotating its axes to (source B, source C, source A). For both probes take (1,5,19). Prescribe the projective first and last factors on indices 0,4,6,10,16,17,18,20,21, and the projective first and middle factors on indices 1,2,3,7,8,11,14,15,19. All eighteen indices are distinct. On these prescribed rows one 18×18 minor of D and one 27×27 minor of Z respectively have determinants

    2102692845120000000,   4867628571924300000000000.

Thus every algorithm containing these eighteen pairs has length at least 23. The source formula verifies all 729 rational coefficient identities and attains 23. This is a restriction on an algorithm that contains the specified pairs. Other rational 22-term lists remain an open case. [Pinned source dataset](https://github.com/dronperminov/rank23_3x3_dataset/tree/500c2942cf213d8506a9be76118d3c8d06ba5c05)

The [Lean proof](ProbeIncidence.lean) checks the coefficient contraction, symmetry of the interpolating map, matrix orthogonality and rank inequality. The kernel-dimension identifications and the simultaneous-probe argument are proved above. The replay checks all source coefficients and both determinants by exact rational arithmetic, and generates integer-scaled minors and inverses for a separate Lean kernel check. Fetch the source with the pinned revision, then run the following from this repository. [Replay code](replays/probe-incidence/check.py)

```bash
python proofs/MatrixMultiplicationRank/replays/probe-incidence/check.py /path/to/3x3x3_m23_76eb8a06dc395942156a0624007baca7185e3ebf_Q.txt --lean /tmp/IncidenceCertificate.lean
lake env lean /tmp/IncidenceCertificate.lean
```
