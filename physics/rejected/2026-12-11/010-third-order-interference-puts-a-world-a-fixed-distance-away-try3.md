# Third-order interference puts a world a fixed distance away from every quantum model

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [010-third-order-interference-puts-a-world-a-fixed-distance-away-try3.lean](010-third-order-interference-puts-a-world-a-fixed-distance-away-try3.lean)

## Result

Assume a world shows genuine third-order interference. Then there is a fixed margin ε > 0 with the following property. Take any "pairwise" model, meaning one that predicts

prob(S, o) ≈ Σ_{i∈S} Σ_{j∈S} D(i, j, o)

for some real kernel D. For every such model there is a slit configuration S and an outcome o where the prediction misses the observed detection probability by at least ε.

Every quantum description is a model of this kind, whatever the Hilbert space dimension, state (pure or mixed), detector POVM or decoherence. If P_i projects onto path i, then Tr(E_o P_S ρ P_S) = Σ_{i,j∈S} Re Tr(E_o P_i ρ P_j). So D(i,j,o) = Re Tr(E_o P_i ρ P_j) works, and classical stochastic models are covered too. The conclusion is therefore more than "the Born rule fails". The world cannot even be *approximated* arbitrarily well by quantum models. For example, there is no sequence of ever larger Hilbert spaces or ever finer detector models whose predictions converge to it. An explicit margin is ε = |I3|/7.

The converse also holds. If no such margin exists, the world has no third-order interference. So the result is equivalent to the hypothesis, which supports it as the right physical content of the claim.

## How it follows from the hypothesis

1. The hypothesis gives disjoint path sets A, B, C and an outcome o with I3(A,B,C,o) ≠ 0. Set ε = |I3|/7 > 0.
2. Define the cross term cr(X,Y) = Σ_{i∈X} Σ_{j∈Y} D(i,j,o). It splits over disjoint unions in each argument (`cr_union_left`, `cr_union_right`).
3. Any pairwise prediction q(S) = cr(S,S) has zero third-order term on disjoint sets (`quad_I3`). Expanding q(A∪B∪C) gives nine cross terms. Each diagonal term XX appears with weight 1 − 2 + 1 = 0, and each off-diagonal term XY with weight 1 − 1 = 0.
4. Suppose a model D missed every configuration by less than ε. I3 is a signed sum of 7 probabilities. The same signed sum of predictions is zero by step 3, so I3 equals the signed sum of the 7 errors. Then |I3| < 7ε = |I3|, a contradiction (`main`).
5. Converse (`reverse`). Suppose I3 vanishes on all disjoint triples. Induction on T, using I3({a},{b},U) = 0, gives prob(insert a T) = prob(T) + prob{a} + Σ_{j∈T} I2({a},{j}) (`step`). A second induction shows prob(S) = Σ_{i,j∈S} D(i,j) exactly, with D(i,i) = prob{i} and D(i,j) = I2({i},{j})/2 (`full`). That gives error zero, which contradicts any margin ε > 0.

## Why the hypothesis is needed

Without third-order interference, step 5 builds an exact pairwise (quantum-type) reproduction of the statistics, so no positive margin can exist. A concrete case is the dark world `w0`, where nothing is ever detected. The zero kernel D = 0 reproduces it exactly, so Result fails (`needs`). The theorem `reverse` shows that Result implies Hypothesis for every world, so Result holds exactly when the wild claim holds.

```lean
/-- Prediction of a "pairwise" (grade-2, quantum-type) model with kernel `D`
for the configuration `S` at outcome `o`. Every quantum model, with any Hilbert
space, mixed state, POVM or decoherence, is of this form with
`D i j o = Re Tr(E_o P_i ρ P_j)`. -/
def pairPred {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (o : Fin m)
    (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- The world stays a fixed distance away from every pairwise (quantum-type) model:
some uniform margin `ε > 0` is beaten by every kernel at some slit configuration
and outcome. -/
def Result (w : World) : Prop :=
  ∃ ε > (0 : ℝ), ∀ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ,
    ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      ε ≤ |w.prob S o - pairPred D o S|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English summary of Result is fair, though it oversells it a little. Result is about every real "pairwise" kernel D, and that set includes all quantum models (D = Re Tr(E_o P_i ρ P_j)). So "a fixed distance from every quantum model" is a weaker statement than what Lean proves, which is fine. Two things are not formalized:
  - The claim that every quantum model has this form is argued in prose only. It also quietly assumes that a set of open slits acts as the projector P_S = Σ_{i∈S} P_i.
  - The line about "ever larger Hilbert spaces" adds nothing. nPaths and nOut are fixed and finite, and any quantum model collapses to a kernel on those finite indices.
  
  Neither point is a real mismatch.
- **From the wild part.** No. Result is just the hypothesis said again. With finitely many paths and outcomes, the world is a vector in ℝ^(2^n × m). The pairwise predictions form a linear subspace of that space, and every subspace of a finite-dimensional space is closed. So "a positive distance from the subspace" means the same as "not in the subspace". By Sorkin's own characterization, "not in the subspace" means the same as "I3 ≠ 0 on some disjoint triple": a measure has grade 2 exactly when it is the diagonal of a bi-additive decoherence functional. The authors admit this themselves ("the result is equivalent to the hypothesis"). The ε = |I3|/7 bound is the triangle inequality applied to a 7-term signed sum. The `reverse` direction is the standard reconstruction D(i,i) = μ{i}, D(i,j) = I2/2. Nothing in Result depends on third-order interference actually happening in nature. It is a robustness reformulation of the definition and adds no physics.
- **Novelty.** Known. The equivalence "I3 = 0 ⇔ grade-2 ⇔ μ(X) = D(X,X) for a bi-additive D" is in Sorkin 1994 and the quantum-measure literature that followed. The "fixed distance" step is elementary finite-dimensional linear algebra.
- **Verdict.** Don't keep it. It is a tautological restatement dressed up as a no-approximation theorem.

Sources:
- [Sorkin, Quantum Mechanics as Quantum Measure Theory (gr-qc/9401003)](https://arxiv.org/pdf/gr-qc/9401003)
- [Sorkin, gr-qc/9903015 (bi-additive I2 / quantum sum rule ⇒ |X| = I(X,X)/2)](https://ar5iv.labs.arxiv.org/html/gr-qc/9903015)
- [Niestegge, Third-order interference (1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Three-slit experiments and quantum nonlocality (1104.0091)](https://arxiv.org/pdf/1104.0091)
- [Quantum Covers in Quantum Measure Theory (0809.1951)](https://arxiv.org/pdf/0809.1951)
