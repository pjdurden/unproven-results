# Genuine third-order interference rules out every quadratic (Born-type) model of the detection statistics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-rules-out-every-quadratic-b-try3.lean](010-genuine-third-order-interference-rules-out-every-quadratic-b-try3.lean)

## Result
Suppose a world shows genuine third-order interference. Then no real kernel `D o i j` can reproduce its detection statistics through the quadratic rule

  prob S o = Σ_{i∈S} Σ_{j∈S} D o i j.

The textbook Born rule with pure-state amplitudes is one case of this rule, with D o i j = Re(conj ψ_i(o) ψ_j(o)). The rule also covers:
- mixed states;
- amplitudes entangled with the detector or the environment;
- generalized measurements;
- every decoherence functional, including kernels that are not positive semidefinite.

So the result says more than "the squared-amplitude rule fails". No theory whose probabilities are a quadratic form in path variables can describe such a world, whatever the Hilbert space, state or measurement. Classical additive models (diagonal D) are ruled out too.

## How it follows from the hypothesis
1. Define the cross sum `pairSum D o X Y = Σ_{i∈X} Σ_{j∈Y} D o i j`. A quadratic model says `prob S o = pairSum D o S S`.
2. When X and Y are disjoint, the cross sum is additive in each argument separately (`pairSum_union_left` and `pairSum_union_right`, from `Finset.sum_union`).
3. So for disjoint X and Y the diagonal splits as XX + YY + XY + YX (`diag_union`).
4. Take A, B, C pairwise disjoint, so A∪B is disjoint from C. Expand all seven terms of Sorkin's I3 using steps 3 and 2. Every diagonal and off-diagonal block then has total coefficient zero, so I3 = 0 in any quadratic model (`quad_I3_zero`).
5. The hypothesis gives disjoint A, B, C and a pixel o with I3 ≠ 0. A quadratic model would force that I3 to be zero, a contradiction. So no kernel D exists (`main`).

## Why the hypothesis is needed
The world `wq` is an ordinary quantum three-slit world with equal real amplitudes 1/3 per slit, so prob S = (|S|/3)². It satisfies all the World axioms. It has genuine second-order interference: I2({0},{1}) = 4/9 − 1/9 − 1/9 = 2/9 ≠ 0. The constant kernel D = 1/9 reproduces its statistics exactly, so Result fails in this world. Without genuine third-order interference, the Born rule and every other quadratic rule remain possible.

```lean
/-- Cross sum of a path kernel `D` over path sets `X` and `Y` at outcome `o`. -/
def pairSum {n m : ℕ} (D : Fin m → Fin n → Fin n → ℝ) (o : Fin m)
    (X Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, D o i j

/-- The statistics of `w` come from the quadratic (decoherence-functional / Born-type)
rule with kernel `D`: `prob S o = Σ_{i,j ∈ S} D o i j`. -/
def QuadraticModel (w : World) (D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ) : Prop :=
  ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut), w.prob S o = pairSum D o S S

/-- No quadratic rule of any kind (pure or mixed Born rule, any decoherence functional,
even a non-positive one) reproduces the detection statistics of `w`. -/
def Result (w : World) : Prop :=
  ∀ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ, ¬ QuadraticModel w D
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** Result says that no real kernel D gives prob S o = Σ_{i,j∈S} D o i j. The English says the same thing. The physics glosses are fair:
- A complex Hermitian D, or Re of a decoherence functional, comes down to its real part.
- Any bi-additive decoherence functional on path subsets is fixed by its values on single paths, so it fits this form.

The claim "whatever the Hilbert space, state or measurement" is broad. Still, it is the standard fact that any bi-additive functional is fixed by its single-path values, so it is not an overclaim of what Result says. The `wq` counterexample in the English is not in the Lean shown here, but it is only commentary.

**From the wild part.** No. That every quadratic measure (a level-2 measure, i.e. one coming from a decoherence functional) has I3 ≡ 0 on disjoint sets is Sorkin's 1994 defining observation. Result is just the contrapositive: I3 ≠ 0 means the measure is not level 2. The proof only expands a bilinear form, so the content comes from known algebra, not from the wild part of the hypothesis. The hypothesis is used purely as "I3 ≠ 0", and the conclusion restates "the measure is not quadratic". The two are essentially equivalent: Sorkin's hierarchy defines the quadratic level as the one where I3 vanishes. This says nothing new about physics. It only states that a nonzero third-order term means the second-order sum rule fails.

**Novelty.** Known. Sorkin, "Quantum mechanics as quantum measure theory" (gr-qc/9401003), sets up the sum-rule hierarchy in which the quadratic level is exactly where I3 vanishes. Later papers take the link between level-2 theories, decoherence functionals and zero I3 as standard: Ududec–Barnum–Emerson (1103.0638), Niestegge (1104.0091) and Dowker et al. (1308.6065). Search used: "Sorkin quantum measure theory third-order interference I3 vanishes quadratic measure decoherence functional".

Verdict: don't keep it. It is a textbook contrapositive.

Sources:
- [Sorkin, gr-qc/9401003](https://ar5iv.arxiv.org/html/gr-qc/9401003)
- [Ududec, Barnum, Emerson, 1103.0638](https://ar5iv.arxiv.org/html/1103.0638)
- [Three-slit experiments and quantum nonlocality, 1104.0091](https://arxiv.org/pdf/1104.0091)
- [Violation of no signaling in higher order quantum measure theories, 1308.6065](https://arxiv.org/pdf/1308.6065)
- [Density cubes and higher-order interference theories, 1308.2822](https://arxiv.org/pdf/1308.2822)
