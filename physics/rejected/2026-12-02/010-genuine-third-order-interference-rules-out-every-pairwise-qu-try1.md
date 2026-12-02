# Genuine third-order interference rules out every pairwise (quadratic) model of the detection statistics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-rules-out-every-pairwise-qu-try1.lean](010-genuine-third-order-interference-rules-out-every-pairwise-qu-try1.lean)

## Result
Suppose a multi-slit world shows genuine third-order interference. Then no choice of real weights `D o i j` reproduces its statistics through the rule

  prob S o = ∑_{i ∈ S} ∑_{j ∈ S} D o i j  for every open-slit set S and every outcome o.

There is one weight for each detector outcome `o` and each ordered pair of slits `i, j`.

This rule covers every model in which probabilities are built from pairs of paths:
- The pure-state Born rule, with `D o i j = Re(ψ_i(o) · conj ψ_j(o))`.
- Mixed states, where D comes from a density matrix.
- Real, complex or quaternionic Hilbert spaces of any dimension, because only the real pair weights enter.
- Classical stochastic paths, where D is diagonal.
- Any decoherence functional, symmetric or not.

So genuine three-path interference does more than rule out one pure-state amplitude model. As long as probabilities come from pairs of paths, no density matrix, no extra hidden dimensions, no change of number field and no noise model can explain the data.

## How it follows from the hypothesis
1. The hypothesis gives mutually disjoint slit sets A, B, C and an outcome o with I3(A,B,C,o) ≠ 0.
2. Assume, for contradiction, that a pairwise weight table D reproduces all the statistics. Then each of the seven probabilities in I3 equals a double sum ∑_{i∈S}∑_{j∈S} D o i j.
3. The pairs A and B, A and C, B and C, and (A ∪ B) and C are all disjoint. So every double sum over a union splits into blocks. For example, the double sum over A ∪ B is the sum of the AA, BB, AB and BA blocks. After full expansion, every term is a combination of the nine block sums ∑_{i∈X}∑_{j∈Y} with X, Y ∈ {A, B, C}.
4. In I3, each diagonal block XX and each cross block XY appears with alternating signs that add up to zero. This is the inclusion-exclusion cancellation: a quantity built from pairs can never see three sets at once. So I3(A,B,C,o) = 0, which contradicts step 1.

## Why the hypothesis is needed
In the world `w0`, nothing is ever detected. There the all-zero table D = 0 reproduces the statistics exactly, so a pairwise model exists and Result fails. This shows Result does not follow from the kinematic axioms alone. Only a nonzero third-order term rules out every pairwise model.

```lean
/-- The detection statistics of `w` have a pairwise (quadratic-measure) model:
real weights `D o i j` for each outcome and ordered pair of paths such that the
probability with slit set `S` open is the sum of the weights over pairs in `S`.
This includes the Born rule for pure or mixed states in real, complex or
quaternionic Hilbert spaces of any dimension, and classical path models. -/
def PairwiseModel (w : World) : Prop :=
  ∃ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D o i j

/-- No pairwise (quadratic) model reproduces the statistics of `w`. -/
def Result (w : World) : Prop := ¬ PairwiseModel w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result is just ¬PairwiseModel w: no real table D reproduces the exact statistics through prob S o = Σ_{i,j∈S} D o i j. The list of covered models in the English is acceptable, since Re⟨ψ_i,ψ_j⟩ is real-valued for pure or mixed states over ℝ, ℂ or ℍ. But the English then says that "no noise model can explain the data." That claims more than the Result. Real experiments measure an approximate I3, and nothing in the Result addresses a noisy or approximate fit, detector nonlinearity or systematic error. It is only about exact reproduction. The extra physics commentary goes beyond the statement, so the answer is NO. If the noise sentence were removed, the core statement would match.
- **FROM_WILD.** This is the contrapositive of Sorkin's founding observation in gr-qc/9401003. Any measure built from a decoherence functional (a "grade-2" or quadratic measure, which includes the Born rule) satisfies the sum rule I3 = 0, because pair-built quantities cancel under inclusion–exclusion. That is the definition of the second rung of the hierarchy. The proof's step 4 simply re-proves this textbook identity. The hypothesis is used only to supply one witness with I3 ≠ 0 that contradicts a known algebraic identity. It is not used in any substantive way. The w0 "necessity" argument is trivial: an all-zero world has a pairwise model. It does not show the result depends on anything non-trivial. Overall, the Result restates what "genuine third-order interference" means in Sorkin's own framework, namely a failure of the quadratic (grade-2) sum rule. It is close to definitional.
- **Physical caveat (hostile).** Even standard quantum mechanics gives nonzero I3 in real three-slit setups once "looped" or non-classical paths are included (Sinha et al.; noted in arXiv:1308.6065). So a measured I3 ≠ 0 does not rule out "every pairwise model" of the physical system. It only rules out the idealized slit-set model, in which each open-slit configuration is a sum over its own paths. The English's sweeping physical conclusion does not survive this.
- **Novelty.** Search for "Sorkin quantum measure theory third-order interference I3 vanishes quadratic measure decoherence functional" found:
  - Sorkin 1994, which defines the hierarchy and shows I3 = 0 for quantum mechanics: https://arxiv.org/abs/gr-qc/9401003
  - Sinha et al. three-slit work, which states that I3 = 0 because interference comes from pairs of paths: https://arxiv.org/abs/0909.4787
  - Niestegge, who treats second-order interference with no third-order interference as the defining mark of quantum theory: https://arxiv.org/abs/1103.0638
  - Higher-order measure theories / density cubes: https://arxiv.org/abs/1308.2822
  - Non-classical paths giving I3 ≠ 0 in standard quantum mechanics: https://arxiv.org/abs/1308.6065
- **Verdict:** not worth keeping. It is a known identity (pairwise ⇒ I3 = 0) restated as its contrapositive, with an overreaching English gloss.

Sources:
- [Sorkin, Quantum Mechanics as Quantum Measure Theory (gr-qc/9401003)](https://arxiv.org/abs/gr-qc/9401003)
- [Three Slit Experiments and the Structure of Quantum Theory (0909.4787)](https://arxiv.org/pdf/0909.4787)
- [Third-order interference and … (1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Density cubes and higher-order interference theories (1308.2822)](https://arxiv.org/pdf/1308.2822)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Three-slit experiments and quantum nonlocality (1104.0091)](https://arxiv.org/pdf/1104.0091)
- [A Generalized Quantum Theory (1402.0159)](https://arxiv.org/pdf/1402.0159)
