# Third-order interference rules out every quantum two-path-kernel model of the detector statistics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [010-third-order-interference-rules-out-every-quantum-two-path-ke-try3.lean](010-third-order-interference-rules-out-every-quantum-two-path-ke-try3.lean)

## Result
Take a world whose statistics show genuine third-order interference. Then no choice of complex numbers D_o(i,j), one for each detector pixel o and each ordered pair of single paths (i,j), can reproduce all of its detection probabilities through the rule

  prob(S, o) = Re Σ_{i∈S} Σ_{j∈S} D_o(i,j)  for every set S of open slits and every pixel o.

Every standard quantum description of a slit experiment has this form. With pure states, D_o(i,j) = conj(ψ_i(o)) ψ_j(o) is the Born rule. With mixed states, general POVM detectors, or which-path entanglement with an environment in any Hilbert space, D_o(i,j) = Tr(E_o ρ_{ji}) for path components ρ_{ji} of the state. The D need not be Hermitian or positive, so the result also excludes non-positive "decoherence functional" models. A single nonzero I3 therefore excludes all of these at once.

The converse also holds and is proved below. Any world with no third-order interference has such a kernel model. The kernel is D_o(i,i) = prob({i},o) and D_o(i,j) = I2({i},{j},o)/2 for i ≠ j. The `blocked` axiom (nothing arrives when every slit is closed) is used in that direction. So the Hypothesis is equivalent to the absence of any two-path kernel model.

## How it follows from the hypothesis
1. Define the cross term cross(K,S,T) = Σ_{i∈S} Σ_{j∈T} K(i,j). For disjoint S and T it is additive in each slot (`cross_union_left`, `cross_union_right`), because finite sums split over disjoint unions.
2. Expand the seven diagonal terms cross(K,X,X) for X in {A∪B∪C, A∪B, B∪C, A∪C, A, B, C}, with A, B, C pairwise disjoint. Each becomes a sum of the nine blocks cross(K,X,Y) for X, Y in {A,B,C}. In Sorkin's alternating combination every block cancels (`cross_I3`).
3. Take real parts. If the world had a kernel model D, then I3(A,B,C,o) would be the real part of that vanishing combination for D_o, so I3 = 0 (`main`).
4. The Hypothesis supplies disjoint A, B, C and a pixel o with I3 ≠ 0. That contradicts step 3, so no kernel model exists.
5. For the converse (`reverse`), assume I3 vanishes on all disjoint triples.
   - I2 is additive in each argument over disjoint sets (`I2_union_right`), and I2(X,∅) = 0 by `blocked`.
   - By induction, I2({a},T) = Σ_{j∈T} I2({a},{j}) (`I2_singleton_sum`).
   - A second induction on S shows prob(S,o) = Σ_{i,j∈S} kerR(o,i,j) (`prob_eq_kernel`). That gives an explicit real kernel model.

## Why the hypothesis is needed
In the world `w0`, where nothing is ever detected, the zero kernel reproduces every probability, so the Result fails there (`needs`). More generally, every Born-rule world has a kernel model. Only a nonzero third-order term, the wild content of the Hypothesis, stops one from existing. `reverse` shows nothing weaker would do: a world has no kernel model exactly when it shows genuine third-order interference.

```lean
/-- Cross term of a two-index path kernel between path sets `S` and `T`. -/
def cross {n : ℕ} (K : Fin n → Fin n → ℂ) (S T : Finset (Fin n)) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ T, K i j

/-- `D` is a quantum (decoherence-kernel) model of the world: every detection
probability is the real part of the kernel summed over pairs of open paths.
This covers the Born rule with pure or mixed states, arbitrary detector effects
and any Hilbert space. -/
def QuantumModel (w : World) (D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℂ) : Prop :=
  ∀ S o, w.prob S o = (cross (D o) S S).re

/-- No two-path kernel model, quantum or otherwise, reproduces the statistics. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℂ, QuantumModel w D
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline, that a nonzero I3 rules out any kernel model with prob(S,o) = Re Σ_{i,j∈S} D_o(i,j), is exactly what `Result` says. The English goes further in two ways. First, it says "the Hypothesis is equivalent to the absence of any two-path kernel model" and that `reverse` is "proved below". The converse is not part of `Result`, and none of the Lean shown contains it: no `reverse`, `prob_eq_kernel`, `I2_singleton_sum` or `needs`. Second, it says the kernel form covers "any Hilbert space". That is a claim about physics, not something formalized; it is broadly correct for finitely many paths, but Lean does not check it. Since the English claims more than `Result`, MATCH is NO.
- **FROM_WILD.** The real content here is the identity "every decoherence-functional or Born-type kernel gives I3 ≡ 0 on disjoint triples". That is a basic fact of quantum measure theory that follows from finite sums splitting over disjoint unions. It does not depend on post-quantum physics being true. `Result` is just the contrapositive of this known fact, with the Hypothesis plugged in as the nonzero I3 witness. The claimed converse makes it even clearer that `Result` is the Hypothesis restated: "no kernel model" is equivalent to "some I3 ≠ 0". By the rule (a restatement, or a consequence of known mathematics), this is NO.
- **NOVELTY.** Sorkin (1994) showed that quantum theory is level 2 in the sum-rule hierarchy, with I3 = 0, and that this comes from μ(X) = D(X,X) for a decoherence functional D. The literature states that a quantal measure is "more or less equivalent" to having a decoherence functional, which covers the converse as well. Gudder's work on grade-2 additive q-measures says the same. The one small extra here is allowing a non-Hermitian D and taking the real part, which changes nothing of substance. Search run: "Sorkin quantum measure grade-2 additivity equivalent decoherence functional representation I3 = 0".
- **Verdict:** not worth keeping. It is a correct but textbook reformulation of Sorkin's I3 = 0 theorem, run as a contrapositive.

Sources:
- [Sorkin, Quantum Mechanics as Quantum Measure Theory (gr-qc/9401003)](https://arxiv.org/pdf/gr-qc/9401003.pdf)
- [Sum-rule hierarchy / generalized measure theory (gr-qc/9903015)](https://ar5iv.arxiv.org/html/gr-qc/9903015)
- [Dynamical collapse models in quantum measure theory (0712.2924)](https://arxiv.org/pdf/0712.2924)
- [Gudder, q-measures and grade-2 additivity](https://www.degruyterbrill.com/document/doi/10.2478/s12175-010-0040-8/pdf)
- [Quantum measure theory notes (IU)](https://iulg.sitehost.iu.edu/qliqc/QMT.pdf)
- [Quantum measure and integration theory (0909.2203)](https://arxiv.org/pdf/0909.2203)
