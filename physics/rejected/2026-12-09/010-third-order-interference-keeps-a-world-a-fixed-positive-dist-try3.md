# Third-order interference keeps a world a fixed positive distance from every quadratic (Born-type) model

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [010-third-order-interference-keeps-a-world-a-fixed-positive-dist-try3.lean](010-third-order-interference-keeps-a-world-a-fixed-positive-dist-try3.lean)

## Result
Take a world whose detection statistics show third-order interference. Then there is a fixed tolerance ε > 0 such that **every** quadratic model of the experiment misses some observed detection probability by at least ε. A quadratic model is any real kernel K(i, j, o) that predicts

  P_K(S, o) = Σ_{i∈S} Σ_{j∈S} K(i, j, o).

This family covers every way ordinary quantum theory can produce multi-slit statistics:
- pure-state Born rule, with K(i,j,o) = Re(ψ_i(o) conj ψ_j(o));
- mixed states and density matrices, any decoherence, and POVM detectors, with K(i,j,o) = Re ρ_o(i,j);
- classical additive statistics, where K is diagonal;
- any Hilbert-space dimension;
- also kernels that are not positive, so it covers more than all of these.

The bound is uniform. No sequence of increasingly complicated quantum models can approximate the data arbitrarily well. The proof gives an explicit tolerance: ε = |I3(A,B,C,o)|/7.

## How it follows from the hypothesis
1. (`quad_I3`) For any kernel K and disjoint A, B, C, the third-order Sorkin combination of P_K is exactly zero. Expanding each P_K over a disjoint union splits it into the nine cross-blocks Σ_{i∈X} Σ_{j∈Y} K. Each diagonal block appears with coefficients +1 −1 −1 +1. Each off-diagonal block appears with +1 −1. Everything cancels.
2. The hypothesis gives disjoint A, B, C and a pixel o with I3(A,B,C,o) ≠ 0. Set ε = |I3|/7, which is positive.
3. Fix any kernel K. Suppose that at every configuration S and pixel o', |P(S,o') − P_K(S,o')| < ε.
4. I3 is a signed sum of seven probabilities with coefficients ±1. By step 1 the matching combination of the P_K vanishes. So I3 equals the same signed sum of the seven deviations d(S) = P(S,o) − P_K(S,o).
5. Each deviation lies in (−ε, ε), so −7ε < I3 < 7ε. That gives |I3| < 7ε = |I3|, a contradiction. So some configuration misses by at least ε.

## Why the hypothesis is needed
In the dark world w0, P is identically 0. The zero kernel reproduces it exactly, so for any ε > 0 no configuration misses by ε, and Result fails. More generally, any world produced by a quantum state is matched exactly by its own kernel. The positive gap exists only because the nonzero third-order term cannot be produced by any quadratic model.

```lean
/-- Prediction of a quadratic (Born-type / density-matrix) model with kernel `K`:
the probability at pixel `o` with slit set `S` open is `∑_{i,j ∈ S} K i j o`. -/
def quadModel {n m : ℕ} (K : Fin n → Fin n → Fin m → ℝ)
    (S : Finset (Fin n)) (o : Fin m) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, K i j o

/-- The world's statistics stay a uniform positive distance away from every
quadratic model: some slit configuration is always mispredicted by at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ K : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ,
    ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      ε ≤ |w.prob S o - quadModel K S o|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The headline says the same thing as `Result`: there is an ε > 0 such that every real kernel K mispredicts some (S, o) by at least ε. The explicit ε = |I3|/7 comes from the proof and is consistent with it. The bullet list of quantum cases (pure states, density matrices, POVMs, any dimension) is commentary about what K can represent. It doesn't add anything to the formal claim. One caveat: the kernel there is really Re ρ_o(i,j), as the English says, and that's fine. Nothing extra is asserted, so YES.

**2. From the wild part.** NO. The result is just the contrapositive of Sorkin's defining 1994 observation: quadratic (Born-type) measures satisfy I3 = 0 on disjoint sets. The wild part, I3 ≠ 0, is used only to pick out the witness and set ε.
- The "uniform gap" adds nothing physical. I3 is a fixed linear functional of 7 probabilities with ±1 coefficients. So |I3(P) − I3(P_K)| ≤ 7·sup|P − P_K| follows from the triangle inequality, and the uniformity over K is automatic. The step "no sequence of quantum models approximates the data" is a one-line consequence of a linear functional being continuous.
- None of the World axioms (nonneg, blocked, subnormalized) is used. The statement is pure linear algebra on the real vector space of functions on 2^n × m. "The data lie outside a closed linear subspace" is equivalent to "there is a positive distance from it", and I3 is the separating functional.
- This is exactly the error-propagation reasoning experimentalists already use when they bound κ from three-slit data (Sinha et al. 2010, arXiv:1007.4193, which is cited in the hypothesis). A restatement of the defining property of the hierarchy plus a triangle inequality doesn't count as a consequence of the wild claim.

**3. Novelty.** KNOWN.
- The core fact, that the Born rule implies I3 = 0, so I3 ≠ 0 means no quadratic model fits, is Sorkin, gr-qc/9401003.
- Using a nonzero measured I3 or κ to exclude Born-rule models within error bars is standard in the experimental literature (Sinha 2010 and its successors). I found no paper that states the "ε = |I3|/7 uniform gap" lemma as such, because it's trivial.
- Searched for: "Sorkin third-order interference quadratic measure I3 vanishes Born rule deviation bound". Relevant hits: Sorkin gr-qc/9401003; Sinha et al. arXiv:1007.4193; arXiv:1810.08221 (many-particle tests of Born's rule); arXiv:1103.0121 ("Multi-order interference is generally nonzero"); arXiv:2308.03446.

Verdict: not worth keeping. It's the defining property of Sorkin's hierarchy restated, with a triangle-inequality bound added.

Sources:
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., Ruling out multi-order interference (1007.4193)](https://arxiv.org/abs/1007.4193)
- [Many-particle interference to test Born's rule (1810.08221)](https://arxiv.org/pdf/1810.08221)
- [Multi-order interference is generally nonzero (1103.0121)](https://ar5iv.arxiv.org/html/1103.0121)
- [Testing the postulates of QM with coherent states (2308.03446)](https://arxiv.org/pdf/2308.03446)
