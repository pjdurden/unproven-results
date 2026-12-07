# Third-order interference rules out every pairwise path-kernel model of the detection data

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [010-third-order-interference-rules-out-every-pairwise-path-kerne-try3.lean](010-third-order-interference-rules-out-every-pairwise-path-kerne-try3.lean)

## Result
Suppose a multi-slit world shows genuine third-order interference. Then no "pairwise path kernel" can reproduce its detection statistics. A pairwise path kernel is an assignment of a real weight D(i, j, o) to each ordered pair of paths (i, j) and each detector pixel o, with the rule that the detection probability for any set S of open slits is

  prob(S, o) = Σ_{i∈S} Σ_{j∈S} D(i, j, o).

This rule covers every version of quantum theory. With a pure state and amplitudes ψ, D(i, j) = Re(ψ_i* ψ_j). With a mixed state, internal degrees of freedom, entanglement with an environment, decoherence, or any POVM detector, D(i, j) is the real part of a decoherence functional. A classical stochastic model is the diagonal case D(i, j) = 0 for i ≠ j. The kernel need not be symmetric or positive, so the result also rules out any non-quantum "quasi-probability" theory whose statistics are built only from pairs of paths. Three-path interference therefore excludes far more than the pure-state Born rule: it excludes every model in which paths act on the detector only two at a time.

The converse also holds (`reverse`). If a world has no third-order interference, an explicit pairwise kernel reproduces all of its statistics. So "a pairwise kernel exists" is exactly the experimentally testable absence of third-order interference.

## How it follows from the hypothesis
1. (`quad` expansion, done inline in `main` with `Finset.sum_union`) Let A and B be disjoint and write Q(S) = Σ_{i,j∈S} D(i, j). Then Q(A∪B) = Q(A) + Q(B) + X(A,B) + X(B,A), where X(A,B) = Σ_{i∈A, j∈B} D(i, j).
2. Apply this to A∪B∪C, A∪B, B∪C and A∪C for pairwise disjoint A, B, C. Every probability in I3 becomes a combination of the nine block sums X(Y,Z) with Y, Z ∈ {A, B, C}.
3. In I3 each block sum appears with total coefficient 0. For example, the coefficient of the AA block is 1 − 1 − 1 + 1. So I3(A, B, C, o) = 0 in any world with a pairwise kernel.
4. The hypothesis gives disjoint A, B, C and a pixel o with I3 ≠ 0. So no kernel exists.

Converse (`reverse`):

5. Suppose I3 = 0 on every disjoint triple. Then for a ∉ T + {b}, the identity I3({a},{b},T) = I2({a},{b}∪T) − I2({a},{b}) − I2({a},T) shows that I2({a}, ·) is additive. Induction on T, with base case prob(∅) = 0, gives I2({a}, T) = Σ_{j∈T} I2({a},{j}) (`I2_single_sum`).
6. Define D(i, i) = prob({i}) and D(i, j) = I2({i},{j})/2 for i ≠ j (`kernel`). Induction on S, splitting off one slit a, together with the symmetry of I2 (`I2_comm`), gives prob(S) = Σ_{i,j∈S} D(i, j).

## Why the hypothesis is needed
In the world `w0`, where nothing is ever detected, the zero kernel reproduces every probability, so `Result` fails there. The same holds for every Born-rule world. The obstruction comes entirely from the nonzero third-order term. The only other ingredient, prob(∅) = 0, is used just in the converse.

```lean
/-- A pairwise path-kernel model of a world: every detection probability is a sum
of contributions from ordered pairs of open paths. This covers the Born rule for
pure and mixed states (real part of a decoherence functional), classical
stochastic models (diagonal kernel), and any non-positive pairwise theory. -/
def PairModel (w : World) (D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ) : Prop :=
  ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- No pairwise path kernel reproduces the world's detection statistics. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ, PairModel w D
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline does match `Result`: if I3 ≠ 0 somewhere, no D with prob(S,o) = Σ_{i,j∈S} D(i,j,o) exists. But the English claims more than `Result` does. (a) It states and relies on a converse (`reverse`): "a pairwise kernel exists" is *exactly* the absence of third-order interference. That converse is not part of `Result` and was not checked as part of Hypothesis → Result. (b) It says the rule "covers every version of quantum theory … any POVM detector." That is physics commentary, and Lean does not formalize it. Also, a POVM element that does not commute with the which-path structure still gives a bilinear form, so the claim is plausible, but it is not proven here. The task says "no more," so the answer is NO.
- **FROM_WILD:** The step is the contrapositive of a textbook identity. Any quadratic form Q(S) = Σ_{i,j∈S} D_ij satisfies I3 = 0 on disjoint sets. That is pure combinatorics: every block X(Y,Z) gets total coefficient 0 in the inclusion–exclusion sum. Nothing physical is used beyond the definition of I3. The proof needs no measure-theory content, positivity, normalization or the "wild" physics. Hypothesis (∃ I3 ≠ 0) and Result (¬ quadratic) are just two descriptions of the same object. Read together with the converse, they are equivalent, so this is a restatement and not a consequence. This is exactly Sorkin's 1994 framing: the grade-2 additive (quadratic) measures are exactly the ones that come from a bi-additive decoherence functional, and I3 is the obstruction. Enlarging the class to non-symmetric or non-positive kernels changes nothing, because I3 kills any bilinear form either way.
- **NOVELTY:** This is known. Sorkin, "Quantum mechanics as quantum measure theory," gr-qc/9401003, sets out the hierarchy of sum rules: I_{k+1} = 0 ⇔ the measure is grade-k additive, and grade-2 ⇔ it comes from a decoherence functional. It is restated in Ududec–Barnum–Emerson (arXiv:0909.4787, "Three slit experiments and the structure of quantum theory"), in Dowker et al., and in Niestegge (arXiv:1402.0159). The search found the I3 hierarchy and the additivity-equivalence results. No source I read spells out the result in exactly this "pairwise kernel" wording, but the content is standard.
- **Verdict:** Not worth keeping. It is a tautological repackaging of the definition of I3 as the obstruction to quadratic (pairwise) measures.

Sources:
- [Sorkin 1994, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Ududec, Barnum, Emerson, 0909.4787](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [A Generalized Quantum Theory, 1402.0159](https://arxiv.org/pdf/1402.0159)
- [Violation of no signaling in higher order quantum measure theories, 1308.6065](https://arxiv.org/pdf/1308.6065)
- [Density cubes and higher-order interference theories, 1308.2822](https://arxiv.org/pdf/1308.2822)
- [Three-slit experiments and quantum nonlocality, 1104.0091](https://arxiv.org/pdf/1104.0091)
- [Third-order interference and…, 1103.0638](https://ar5iv.arxiv.org/html/1103.0638)
