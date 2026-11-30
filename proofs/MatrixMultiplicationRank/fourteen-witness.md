# Excluding a fourteen-term full-output witness

In an exact rational 3×3 formula of length at most 22, **every full-output middle-factor witness at a sufficiently generic probe has support at least 15**. The earlier bound gave fourteen and identified a smooth conic at equality. This proof eliminates equality. A witness with two-dimensional output support requires at least thirteen terms. The other interpolation alternative remains possible. [Definitions and earlier bound](probe-incidence.md)

## Equality gives a polynomial evaluation quotient

Extend scalars to the complex numbers. Let G be the active indices of a nonzero middle-factor witness, take |G|=14, and assume its physical middle inputs span the whole three-dimensional output space Z through their images. The witness is an isomorphism from the three-dimensional probe parameter space onto H⊂Hom(Y/⟨η⟩,Z). The rank of multiplication restricted to H on three right-hand columns is at most 14−3=11. The three-dimensional quotient theorem supplies a rank-one basis zⱼλⱼ of H. Its three zⱼ are independent and each λⱼ is a nonzero covector on Y annihilating η. [Restriction classification](three-dimensional-quotients.md)

All active first-factor values Aᵢη lie on a smooth conic in the projective plane of X. Choose a coordinate on its parameter line with every support parameter tᵢ finite. After a basis change on X write Aᵢη=sᵢ(1,tᵢ,tᵢ²)ᵀ with sᵢ≠0. Normalize aᵢ=Aᵢ/sᵢ and cᵢ=dᵢsᵢ²Cᵢ, where dᵢ are the witness multipliers. For p a polynomial of degree at most two, let B(p) be its associated physical input in H. For every first input T:X→Y, the restricted formula reads

    B(p) T = Σᵢ p(tᵢ) tr(aᵢ T) cᵢ.

Put E=ℂᴳ and let Qₖ⊂E consist of the evaluations of polynomials of degree at most k at the tᵢ, with repeated coordinates retained. The map Ψ:E→Hom(X,Z) sending a coefficient list to its combination of cᵢ is onto by full output support. Its kernel contains Q₄ by the quadratic vanishing identity. The earlier no-two-lines result gives at least five distinct conic points, so dim Q₄=5. Dimensions give ker Ψ=Q₄. In particular W=E/Q₄ is the nine-dimensional physical output space.

## Each parameter occurs at most twice

Let J be the set of m indices with the same t-value t₀. Every vector h supported on J with Σhᵢ=0 annihilates Q₄ for the coordinate pairing. Hence hᵢ=L(cᵢ) for a unique linear functional L on the physical output. Applying it to the restricted formula gives

    L(B(p)T) = p(t₀) tr(Dₕ T),    Dₕ=Σᵢ hᵢaᵢ.

The map h↦Dₕ is injective. Indeed Dₕ=0 makes L vanish on every B(p)T, whose span is the whole output. Choose one basis polynomial pⱼ with B(pⱼ)=zⱼλⱼ and pⱼ(t₀)≠0. Writing L as a trace pairing shows that Dₕ belongs to X⊗⟨λⱼ⟩ for every such h.

Take η also outside all proper algebraic sets on which Aᵢη and Aⱼη accidentally become proportional. For two linear maps whose values are proportional at every vector, either they have a common one-dimensional image or they are proportional. If one has rank at least two, compare two inputs with independent images and their sum; linearity then gives the same proportionality coefficient on all inputs. If a group of size at least two contained a matrix of rank at least two, normalization would make all its aᵢ equal. This would give Dₕ=0 for every zero-sum h, contradicting injectivity. Thus every repeated group has common rank-one image ⟨x⟩. All Dₕ then lie in (⟨x⟩⊗Y*)∩(X⊗⟨λⱼ⟩)=⟨xλⱼ⟩. As a result m−1≤1. There are at least seven distinct parameters.

## Two distinct right covectors would give an impossible cubic

Choose ξ∈Y with λⱼ(ξ)≠0 for all j. For v∈X* let fᵥ∈E have coordinates v aᵢξ. For a second vector ξ′ define f′ᵥ in the same way. Write B(p)=Σⱼ bⱼ(p)zⱼλⱼ, where the bⱼ are a basis of the dual of the quadratic polynomial space. The products p fᵥ modulo Q₄ span W as p and v vary. Indeed Ψ(p fᵥ)=B(p)ξv and p↦B(p)ξ is an isomorphism onto Z.

There is an operator S on polynomials of degree at most two specified by bⱼ(Sp)=λⱼ(ξ′)bⱼ(p)/λⱼ(ξ). The physical outputs of p f′ᵥ and (Sp)fᵥ agree, so their difference is in Q₄. If the λⱼ are not all proportional, choose ξ′ to make S nonscalar. At least one of

    h=t S(1)−S(t),    h=t S(t)−S(t²)

is a nonzero polynomial of degree at most three. Otherwise S acts by multiplication by S(1), and S(t²)=t²S(1) has degree at most two, forcing S(1) constant. Subtracting the two consecutive identities p f′ᵥ−(Sp)fᵥ∈Q₄ gives h fᵥ∈Q₅ for either h. Hence h(p fᵥ)∈Q₇. Also h Q₄⊂Q₇. As Q₄ and the p fᵥ span E, coordinatewise multiplication satisfies hE⊂Q₇.

This is impossible on fourteen coordinates with multiplicity at most two. A repeated parameter must be a root of h; otherwise h times a coordinate unit at one copy fails to agree on the two copies, as all polynomial evaluations must. There are at most three repeated parameters, so there are at least eleven distinct parameters. Choose one that is not a root of h. Multiplying its coordinate unit by h would give a degree-at-most-seven polynomial vanishing on all the other distinct parameters but nonzero at this one. There are at least ten other parameters. This contradicts the root bound.

## A common right covector costs at least sixteen active terms at length 22

If all λⱼ are proportional to λ, the indices outside G are precisely those with im Bᵢ⊂ker λ. Indeed, B(p)=z(p)λ and z(p) spans Z. Choose η also outside the finitely many proper planes that arise as the span of the images of some subset of the Bᵢ. Since η∈ker λ, the outside images cannot span that plane. They must all lie in one line. The line occupancy bound allows at most six such terms at r=22, giving |G|≥16. This argument for a generic probe applies at every support size. [Line occupancy theorem](occupancy.md)

## A second exclusion using the restricted first factors

The λⱼ must therefore span one line ⟨λ⟩. Write F=ker λ⊂Y, which contains η. For any ξ′∈F, the physical output B(p)ξ′v vanishes. Consequently Q₂ f′ᵥ⊂Q₄ for every v. Taking p=1 shows that f′ᵥ is the evaluation of a polynomial g of degree at most four. Taking p=t² says that t²g agrees with a polynomial of degree at most four at all support parameters. There are at least seven distinct parameters and the difference has degree at most six, so this is a polynomial identity. Thus deg g≤2 whenever g≠0.

Choose ξ′ completing η to a basis of F. Applying the last conclusion to a basis of X* gives a single linear map R:X→X with aᵢξ′=R aᵢη for all i∈G. After undoing the scalings, the restrictions Aᵢ|F for these fourteen indices span at most three dimensions: they are the pairs (x,Rx). The indices in G are exactly those with im Bᵢ not contained in F. This follows since B(p)=z(p)λ with z(p) spanning Z and the nonzero dᵢ detect the middle factors precisely on G.

Now view F as an image plane for the middle coefficient list. The at most r−14≤8 remaining terms alone compute its internal rectangular quotient by the span of Aᵢ|F for i∈G. Since that span has dimension at most three inside a six-dimensional coefficient space, its annihilator contains a three-dimensional space of 3×2 matrices. Every such restricted multiplication on three columns has rank at least nine. This contradicts the eight available terms. [Plane quotient bound](occupancy.md)

## Two-dimensional output support requires thirteen terms

Now suppose the images of H span a plane Z′ rather than all of Z. Here H is a hyperplane of the four-dimensional space of maps from Y/⟨η⟩ to Z′. Its restricted multiplication on three columns has rank nine by the same three-dimensional restriction theorem. The general support bound gives |G|≥12. By the no-two-lines property, removing any two indices of G leaves projected directions spanning X. Otherwise the surviving directions would lie on a projective line and the two removed points on a second line. Thus one may protect any one or two specified indices when eliminating three independent first forms by adding ηv to the first input.

Let e be the dimension of the span of the projections of Cᵢ, i∈G, to Hom(X,Z/Z′). Since at most eleven original Cᵢ can have image in Z′, we have e≥1. Choose min(2,e) indices giving independent projected output factors. Protect those indices in the first-form elimination. In the resulting restricted algorithm, every target output has zero projection modulo Z′. The selected independent projections of the retained output factors allow another min(2,e) terms to be removed: choose a basis of *all* those projections containing the selected ones, subtract a linear function of the outside projection from the inside components to kill the basis terms, and recover the same target. The retained middle-input map still computes the full restriction. Consequently

    |G| ≥ 3 + min(2,e) + 9.

This rules out support twelve. At support thirteen it forces e=1. Equivalently all thirteen Cᵢ carry one fixed plane in X into Z′, since their maps into Z/Z′ are multiples of a single linear functional. The argument uses the previously established plane occupancy and restricted rectangle bounds. [Substitution lemma](DirectSumSubstitution.lean)

Lean 4.19 verifies the consecutive polynomial identity, the dimension comparison for a repeated group, the cubic trap for arbitrary multiplicity-two evaluation lists, and the seven-point quadratic implication. The quotient and rank-one geometry are proved above. [Lean proof](ConicWitness.lean)

The genericity required here discards finitely many proper loci determined by a putative formula. Every rational formula can be tested after complex scalar extension, where both the smooth-conic parametrization and that choice of probe are available. The conclusion constrains the full-output witness branch of the two-probe inequality and leaves the unrestricted 22-product question open.
