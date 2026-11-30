# Numerical exclusions: build and provenance

The optional numerical certificate proves

```lean
NumericalExclusions.excludes_all {I} (hI : MainPhaseCertificate I) :
  ∀ q, q < 27 → ¬ I (3906 + 6561*q) 8
```

`FourStateExclusion.lean` combines this with the independent paired-ternary
pumping theorem. Its `checkpoint_excluded` and `no_certificate` theorems rule
out a padding-invariant paired-ternary DFA with at most four states whose
numeric language is a main-phase certificate containing `checkpointCounter`.
They do not decide the blank machine's behavior or exclude larger automata.

## Verified build

The full numerical build passed all 35 modules: the generic `JointOrbit`
bridge, 33 generated chunk modules, and the final exclusion theorem. It
checked 131 segments covering 104817 shared main updates without repeating
successful chunks. The bounded build took **114.802 seconds**, against a
600-second budget. Peak sampled process-tree RSS was **1,835,302,912 bytes**
(about 1.71 GiB), against an 8 GiB budget. Memory was sampled every 0.25 seconds
and included the compiler, launcher, and Python monitor. Lean used a 65536 KiB
thread stack and one thread. The default stack was not separately tested.

Every concrete segment equality uses `decide +kernel`. The numerical theorem
has only `propext` and `Quot.sound` as axioms. The two joined four-state
exclusion theorems additionally use the standard `Classical.choice` axiom
through the pumping proof. No `native_decide`, `sorry`, or new axiom is used.
The joined module was compiled using the saved checked numerical oleans;
none of the successful numerical chunks was recompiled for this final link.

The machine-readable record
[`numerical_exclusions_build.json`](numerical_exclusions_build.json) preserves
per-module timings, source and olean hashes, dependency hash chains, theorem
axiom audits, toolchain information, and the resource measurements. It is a
provenance record, not a substitute for Lean checking. Independent read-only
audits checked the generic bridge, all segment/composition indices and
rejection applications, and the final conjunction. A separate full-counter
replay matched every generated endpoint and the residue hash.

## Reproduction and explicit audit

Run from the repository root after the light Moonlight dependencies,
including `ResetInverse`, `MainPhaseCertificate`, and `TernaryPumping`, have
been built:

```sh
python3 proofs/LucysMoonlight/generate_numerical_exclusions.py \
  proofs/LucysMoonlight/numerical_exclusions.json \
  proofs/LucysMoonlight
python3 proofs/LucysMoonlight/build_numerical_exclusions.py \
  --lake lake --seconds 600 --memory-gib 8
lake env lean -s 65536 -j 1 \
  proofs/LucysMoonlight/FourStateExclusion.lean
```

Use the configured `ELAN_HOME`/`PATH`, or pass an absolute Lake executable with
`--lake`, if the toolchain is installed outside the default location. The
builder preserves completed oleans, logs, and
`.lake/build/numerical-exclusions-progress.json` on success, failure, or a
resource limit. A later invocation reuses successful modules whose source
and imported-dependency hash chain still matches. Do not repeatedly restart
the full build when a saved progress manifest is available.

`NumericalExclusions.lean`, its generated chunks, and `FourStateExclusion.lean`
are deliberately outside the default root imports. `JointOrbit.lean` contains
only the small generic proofs and can be included in the light audit.

## Endpoint and metadata conventions

The final rejection witness is the orbit state at **step 104817**, after
104817 updates. Its half-counter has **148324 bits**. The native source file
also hashes residues at positions **0 through 104817**, which is 104818
residues. While collecting the last residue, its loop advances once more to
step 104818; that extra successor has **148325 bits**. Thus the source field
`verified_endpoint_bits: 148325` describes the extra successor, not the final
witness used by Lean. The source JSON and its hash were preserved unchanged.

The source JSON SHA-256 is
`c4bddcc1fc4e403d4b2bcbcea7fff9a1c8279e8612b874a2314f721020c99137`.
The residue-prefix SHA-256 is
`8449577ef31fd889bb42bfc0ab822cfa7a191562256f65c58dd8d7f1f7391bc7`.
The generator independently recomputes the bounded orbit; all endpoint
numerals remain untrusted until their segment equalities pass in Lean.
