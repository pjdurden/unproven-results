# Genuine third-order interference rules out every pairwise-quadratic probability rule, including the Born rule for pure or mixed states

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-rules-out-every-pairwise-qu-try1.lean](010-genuine-third-order-interference-rules-out-every-pairwise-qu-try1.lean)

## Result
Suppose a multi-slit world has genuine third-order interference. Then its detection statistics cannot be written as
prob S o = ∑_{i∈S} ∑_{j∈S} K_o(i,j)
for any real kernel K. The kernel is allowed to depend on the outcome and is not required to be positive, symmetric or normalised.

This form covers every probability rule that is built from pairs of paths. Two cases matter most:
- **Pure states (the Born rule):** if path i reaches outcome o with amplitude ψ_i(o), a vector in a Hilbert space of any dimension, then ‖∑_{i∈S} ψ_i(o)‖² = ∑_{i,j∈S} Re⟨ψ_i(o), ψ_j(o)⟩.
- **Mixed states and decoherence functionals:** probabilities written as Tr(ρ E_i† E_j) summed over i, j, and general decoherence functionals, have the same form.

So such a world rules out more than squared amplitudes. No Hilbert space, no density matrix and no change of dimension can reproduce its statistics.

## How it follows from the hypothesis
1. **Splitting a pair sum (`pair_split`).** For disjoint path sets S and T, a pair sum over S ∪ T breaks into four parts: the S-S sum, the T-T sum, and the two cross sums S-T and T-S.
2. **Cross sums are additive (`cross_union`, `cross_union'`).** If A and B are disjoint, a cross sum against C over A ∪ B equals the sum over A plus the sum over B. This holds in either slot.
3. **Quadratic rules have zero third-order term (`I3_quadratic_zero`).** Let A, B, C be mutually disjoint. Then A ∪ B is disjoint from C. Expand Q(A∪B∪C), Q(A∪B), Q(B∪C) and Q(A∪C) with step 1, and split the cross sums involving A ∪ B with step 2. Every diagonal and cross term then appears with total coefficient zero, so Sorkin's I3 vanishes for any kernel.
4. **Contradiction (`main`).** The hypothesis gives disjoint A, B, C and an outcome o with I3 ≠ 0. If a kernel K reproduced the statistics, substituting it into I3 would make I3 = 0 by step 3. That is a contradiction.

## Why the hypothesis is needed
The world `w0` has no detections at all, and the zero kernel reproduces its statistics exactly. So the Result does not hold for every world. Without third-order interference, a quadratic (Born-type) description can still exist.

```lean
/-- The statistics of `w` cannot be produced by any pairwise-quadratic rule:
there is no real kernel `K o i j` (one per outcome, any sign, no symmetry or
positivity required) with `prob S o = ∑_{i ∈ S} ∑_{j ∈ S} K o i j`. Born-rule
probabilities `‖∑_{i∈S} ψ_i‖²`, for pure or mixed states in any Hilbert space,
all have this form. -/
def Result (w : World) : Prop :=
  ¬ ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
      ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only this: no real per-outcome kernel K exists with prob S o = Σ_{i,j∈S} K o i j. The English goes further in three ways, and none of them is in the Lean:
  - (a) "Born rule for pure or mixed states" and "decoherence functionals" are claimed to have this form. That appears only in a docstring and is never proved.
  - (b) "No Hilbert space, no density matrix and no change of dimension can reproduce its statistics" is stronger than the Lean. It quietly assumes that opening slit set S always adds up fixed single-path amplitudes. Known corrections from non-classical paths and boundary conditions in real three-slit setups break that assumption (see 1308.6065 and related work).
  - (c) "Every pairwise-quadratic probability rule" is an informal category. The Lean pins down only one form of it.
  The core statement matches, but the extra physical claims go too far, so I answer NO.
- **FROM_WILD.** The Result is the contrapositive of Sorkin's 1994 basic observation: a measure of grade 2 (built from pairs, i.e. a kernel sum over i,j ∈ S) has I3 = 0 on disjoint sets. The proof (`pair_split`, `cross_union`, `I3_quadratic_zero`) is just inclusion–exclusion algebra for a bilinear form. Given `blocked`, the converse also essentially holds: if I3 = 0 for all disjoint triples, then μ(S) = Σ_i μ({i}) + Σ_{i<j} I2(i,j), which is already a kernel form. So Hypothesis and Result are close to the same statement. This is a definitional restatement and known mathematics, not a consequence of the "wild" physics. The `w0` example ("hypothesis is needed") only shows that the statement is not trivially true for every world. Nothing new is gained.
- **NOVELTY.** This is Sorkin's sum-rule hierarchy in gr-qc/9401003: grade-2 measures, quantum mechanics as the grade-2 level, and I3 = 0 for quantum measures. It is restated in the three-slit literature (Sinha et al. 2010; Ududec–Barnum–Emerson 2011; Niestegge). Search used: "Sorkin quantum measure theory third-order interference I3 vanishes Born rule grade 2 measure". Not worth keeping.

Sources:
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://ar5iv.arxiv.org/html/gr-qc/9401003)
- [Third-order interference and... (1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Ududec, Barnum, Emerson (0909.4787)](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Three-slit experiments and quantum nonlocality (1104.0091)](https://arxiv.org/pdf/1104.0091)
- [Interference in Quantum Mechanics (2508.12940)](https://arxiv.org/pdf/2508.12940)
