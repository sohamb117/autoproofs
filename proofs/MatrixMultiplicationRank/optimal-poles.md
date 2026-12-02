# Which products must attain the largest pole?

Let a rational identity of length r ≤ 22 compute ordinary 3×3 matrix multiplication. At a point p of the product of three reduced Q₂ buildings, put

    hᵢ(p) = log₂(‖Aᵢ‖ ‖Bᵢ‖ ‖Cᵢ‖),     d(p) = max(0, h₁(p), …, hᵣ(p)).

The norms are the cyclic operator norms in [the seven-term proof](seven-term-obstruction.md). A marked tensor is integral in a lattice model exactly when hᵢ ≤ 0. Write δ for the minimum of d. The minimum exists and is positive.

**Theorem.** For every specified label i, there is a balanced certificate F avoiding i, using at most seven other labels and at most 13 characteristic coefficients, such that

    δ = −v₂(F) / deg(F).

Here deg is the total polynomial degree in the marked simple tensors. Every label occurring in F attains hⱼ(p)=δ at **every** optimal model p. Thus the selected small witnesses are among the most singular terms, including when the complement also has poles.

### Optimizing the certificate

The following argument also works on a sublist, with the minimum clipped at zero as in d. For a nonzero coefficient c_d(W) of a word of length ℓ, let D=dℓ. Uniformly scaling each marked tensor by a scalar of valuation t shifts its valuation inequality from γ+w·z≥0 to

    γ + w·z + D t ≥ 0.

For rational t≥0 these shifted inequalities admit z exactly when there are vertex norms in the Q₂ building with all hᵢ≤t. In one direction rationalize a feasible apartment, realize its weights and the uniform scalar by ramification, and make the scaled arrows integral. In the other direction take a rational solution of the inequalities, realize it and the scalar over a common totally ramified field, and apply the spanning-list stable-lattice argument with scaled matrix-unit padding if necessary. Restrict the resulting norms to Q₂ and remove the common scalar from the bound. This uses exactly the two directions of the [integral-model criterion](balanced-cycles.md) and [its padding extension](seven-term-obstruction.md).

By rational linear programming the smallest feasible t≥0 is attained and rational. Feasibility for sufficiently large t follows already in fixed standard bases. Farkas' lemma gives its value as the maximum of zero and the ratios −Σmγ/ΣmD over nonzero m≥0 with Σmw=0. When this ratio set is nonempty, normalize ΣmD=1. Its feasible set is compact, and a maximizing vertex is rational. Clearing denominators yields a balanced product F; ΣmD is its marked-tensor degree. As in the earlier certificate, the augmented columns (D,w) have rank at most 2r−1. The rational optimum over the inequalities is also the minimum over all real building points: a smaller value at a real point would supply a feasible rational threshold strictly between the two values. Denote each sublist's minimum by δ_J.

For a threshold t the sets hᵢ≤t are geodesically convex by the same apartment calculation as for t=0. Take t=max δ_J over all nonempty subsets of size at most seven. Helly's theorem gives a point for the full family at this t. Hence the full optimum equals the maximum of the seven-label optima. If positive, it is witnessed by a ratio using at most 2·7−1=13 coefficients. For r≤22 positivity follows from Tomar's binary lower bound by ramification and reduction as before. [Ivanov, Theorem 1.1](https://doi.org/10.3934/era.2014.21.109) · [Tomar, Theorem 1.1](https://arxiv.org/abs/2610.11823v3)

An attaining F of degree D has valuation −Dδ. In an optimal lattice model, multiply every term by a scalar of valuation δ, enlarging by total ramification if required. All normalized terms are integral, and the normalized F is a unit. F is an integer polynomial homogeneous, of positive degree, in every labelled tensor occurring in it. If one such tensor were strictly inside the integral lattice, every monomial would vanish in the residue field. This contradiction forces each supported label to attain δ. The same conclusion holds for an arbitrary real optimal point: in its apartments impose all hⱼ≤δ and, for the allegedly smaller label, hⱼ≤δ−ε for some rational ε>0. Rationalizing those inequalities gives the same contradiction.

Finally the tensor equality forces the positive maximum hᵢ(p) to be attained at least twice at every p. In a fixed product of apartments use the weighted coordinate supremum norm on the tensor space. It gives the displayed product of operator norms on simple tensors and has norm one on the matrix-unit tensor T: the weights cancel along every closed coordinate triangle. If the largest term norm exceeded one and were unique, the ultrametric inequality would give that same norm to T. Deleting any one label therefore preserves d(p) pointwise and hence preserves δ. Applying the seven-label ratio result to the remainder proves the theorem.

### Two or three maximally polar terms

Choose an optimal model over a totally ramified field K, with uniformizer π. For any specified set of labels attaining the maximum at an optimal real point one can preserve exactly that set: in its apartments fix one attaining coordinate per maximal label, and keep a rational strict margin for the others before rationalizing. Write v₂(π^h)=δ with h>0. Each maximally polar marked tensor scaled by π^h is integral, primitive, and reduces to a nonzero simple tensor over F₂. Their residues sum to zero because π^h T and the scaled terms below the maximum all reduce to zero.

A useful restriction on these residues comes from optimality. If bases and integer weights on the three binary vertex spaces strictly increase the valuation of every nonzero entry of each maximal tensor, lift those bases to lattice bases. Perturb the vertex weights by a sufficiently small rational positive multiple of the chosen weights. The formerly unit entries of each normalized maximal tensor then have strictly positive valuation; formerly nonunit entries and nonmaximal tensors have a positive margin and keep it. After a further totally ramified extension this gives a strictly smaller largest pole. Restriction to Q₂ gives a point with the same upper bound, which contradicts optimality.

* **Two maximal terms.** Their binary residues coincide, so write their common factor triple as (a,b,c). If abc were nilpotent, the block arrow operator on X⊕Y⊕Z with components a,b,c would be nilpotent. Indeed its third power has diagonal blocks abc,bca,cab, and cyclic rotation of a nilpotent product is nilpotent. Choose bases respecting the image filtration of its powers separately at the three vertices. Weight each basis element by its filtration depth. Each nonzero arrow entry strictly increases the weight, contradicting the preceding paragraph. Hence some coefficient of degree d=1,2 or 3 of the characteristic polynomial of abc is nonzero. On each of the two original terms the corresponding coefficient has valuation exactly −dδ, because scaling the tensor by π^h scales its cycle matrix by π^h up to a change of basis. Thus both labels already give single-term pole certificates. In particular dδ is a positive integer.
* **Three maximal terms, all single-term cycle coefficients integral at 2.** The three nonzero binary simple tensors sum to zero. Any two must share two factors: if two factor pairs were independent, flattening on one of those axes would give rank two to their sum. Over F₂ a proportionality between nonzero vectors is equality. After rotating the factors, their triples are (a₁,b,c), (a₂,b,c), (a₁+a₂,b,c). Put N₁=a₁bc and N₂=a₂bc. The three matrices N₁,N₂,N₁+N₂ are nilpotent. Indeed the original cycle coefficients are integral, whereas normalization multiplies their positive-degree coefficients by positive powers of π^h.

If every word of length three in N₁,N₂ vanished, then all sufficiently long paths in the three-vertex graph with arrows a₁,a₂,a₁+a₂,b,c would vanish. A long path contains three consecutive complete trips around X and the third choice of a is a sum of the first two. The descending filtration by sums of images of paths of length k is graded by vertex and eventually zero. As in the two-term case its weights strictly increase along all these arrows, contradicting optimality. Therefore some length-three word is nonzero. The binary-pencil lemma checked in `MaximalPolePencils.lean` now gives

    rank N₁ = rank N₂ = rank(N₁+N₂) = 2,
    ker N₁ ∩ ker N₂ = 0,     im N₁ + im N₂ = F₂³.

In particular bc is invertible, since its kernel is killed by both Nᵢ. Hence both b and c are invertible, the aᵢ matrices have rank two, have zero common kernel, and their images jointly span the vertex space.

**Every physical axis rank sum is at least 30 in the three-term case above.** Use the [mixed defect identity](structural-defect.md): the total rank sum on the A axis is 27+rank K_A, where its (i,j) block is δᵢⱼ Aᵢ−AᵢBⱼCᵢAⱼ. For the three marked terms use representatives with Bᵢ,Cᵢ integral primitive and π^h Aᵢ integral primitive, having residues b,c,aᵢ as above. These are legal term rescalings. The 3-by-3 principal block array of π^(2h)K_A has reduction with blocks −aᵢbc aⱼ. Its rank is three: the vertical stack of the aᵢ is injective, bc is invertible, and their horizontal concatenation is surjective. The corresponding arrays of π^h K_B and π^h K_C reduce to blocks −bc aᵢb and −c aⱼbc respectively. The first is constant across each block row and has rank three by injectivity of the stack. The second is constant down each block column and has rank three by surjectivity of the concatenation. Each nonzero binary minor lifts to a nonzero minor over K. Each of the three full defects therefore has rank at least three, proving the claim.

Consequently, **if any axis is saturated, at least four terms tie for the largest pole at every optimal model**. For example, saturation on A gives AᵢBᵢCᵢAᵢ=Aᵢ for every i, making each AᵢBᵢCᵢ an idempotent. All its characteristic coefficients are integral. Cyclic rotations have the same characteristic polynomial. The two-maximal case would force a pole in one of these coefficients, the three-maximal case would force all axis rank sums to be at least 30, and saturation means an axis rank sum of 27.

### The denominator of the optimum with at most three ties

**For any formula under consideration, if at most three terms attain the optimal pole δ, then its reduced denominator is 1, 2 or 3.** Here there is no hypothesis on the original single-term coefficients. If any normalized maximal cycle is nonnilpotent, some degree d≤3 characteristic coefficient is a unit in the normalized matrices. Its original rational value has valuation −dδ, an integer, as in the two-term argument. This also covers every two-term tie.

If all normalized maximal cycles are nilpotent, a three-term tie yields the same pencil N₁,N₂,N₁+N₂ as above: the earlier argument required only nilpotence in the residue field. The kernel-checked `small_traces` alternative gives either

    tr(N₁² N₂) = 1,

or both

    tr(N₁² N₂²) = 1,     tr(N₁² N₂ N₁ N₂²) = 1

in F₂. The matrices N₁,N₂ lift to the corresponding normalized **individual** cycles, even when the common binary factors came from different rational lifts. Each degree-k trace lifts to π^(kh) times the trace of a rational word in those original cycles, in the same vertex basis up to conjugation. A unit residue therefore forces kδ to be an integer. In the first case 3δ is integral. In the second, both 4δ and 6δ are integral, so 2δ is integral. Thus a minimum with reduced denominator at least four forces at least four tied terms in every optimal model. The [exact example with δ=4/5](binary-pole-flow.md) illustrates this restriction at length 23, since its positive pole and complete tensor identity give the same leading-residue argument.

For denominator at least ten, every optimal model has at least six maximal terms. At denominator greater than three, a four-term maximum splits into two equal pairs in distinct degree triples. [Degree cancellation](optimal-degree-packets.md) · [Sharp two-triple bound](two-degree-bound.md)

### Verification

`MaximalPolePencils.pencil` in namespace `MatrixRank` kernel-checks the finite alternative for every two binary 3×3 matrices and their sum, using three-bit column vectors and all 512 possible matrices. Its printed axioms are `propext` and `Quot.sound`. The mixed defect rank identity is proved in `StructuralDefect.lean`. The optimization, valuation, filtration, lifting, and assembly into the maximal-pole conclusions are written proofs. These implications leave the unrestricted rational rank open.
