# Everpresent Λ exceeds the matter density by any prescribed factor with positive probability at every epoch

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [060-everpresent-exceeds-the-matter-density-by-any-prescribed-fac-try2.lean](060-everpresent-exceeds-the-matter-density-by-any-prescribed-fac-try2.lean)

## Result
Take any world that satisfies the hypothesis, any epoch k and any factor M. With strictly positive probability, the dark energy at epoch k is larger in magnitude than M times the ambient matter density:

P( |ρ_Λ(k)| > M ρ_M(k) ) > 0 for every k and every real M.

Clause (2) of the hypothesis makes the dark energy's r.m.s. size match the matter density to within a factor 10. Even so, its distribution has no upper bound at any epoch. Any degree of dark-energy dominance (100 times, 10^6 times, or more) has nonzero probability at every cosmic time. Its likely size stays tied to matter, but no finite bound holds for every history. So the "comparable to ambient density" statement is about typical size only and cannot be turned into a bound that holds history by history.

## How it follows from the hypothesis
1. From the hypothesis, take the fixed coupling α ≠ 0. Also take the almost-sure identity ρ_Λ(k) = α (N_k − V_k)/V_k, where N_k = cnt k is the number of atoms in the causal past.
2. Every shell volume ΔV_i is positive, because V > 0 and the pasts grow (`dV_pos`). So every Poisson weight e^{-ΔV} ΔV^n / n! is positive. By the law of the sprinkling, every finite cylinder of shell counts therefore has positive probability (`cylW_pos`).
3. Pick an integer n > V_k + V_k |M ρ_M(k)| / |α|. Then take the history pattern where shells 0..k−1 are empty and shell k holds n atoms (`spike`). On this cylinder N_k = n (`cnt_of_zero`), and the cylinder has positive probability by step 2.
4. The set where the identity in step 1 fails is null. So the cylinder minus that null set still has positive measure (`pos_of_ae`).
5. On what remains, the fluctuation D = (n − V_k)/V_k is greater than |M ρ_M(k)|/|α| > 0. So |ρ_Λ(k)| = |α| D > |M ρ_M(k)| ≥ M ρ_M(k).

## Why the hypothesis is needed
The structural axioms of a `World` (FRW scaling, the Poisson law of the atoms) say nothing about ρ_Λ. In the world W0 the dark energy is identically 0. There, for k = 0 and M = 1, the event |ρ_Λ| > ρ_M is empty, so its probability is 0 and Result fails. The result needs exactly the wild content of the hypothesis: dark energy is a nonzero multiple of the Poisson noise in the count of spacetime atoms. That noise is unbounded above.

```lean
open MeasureTheory

/-- At every epoch, the dark energy exceeds any prescribed multiple of the ambient
matter density in magnitude with strictly positive probability. -/
def Result (w : World) : Prop :=
  ∀ (k : ℕ) (M : ℝ), 0 < w.P {ω | M * w.rhoM k < |w.rhoL k ω|}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** `Result` says: for every epoch k and every real M, P{ω : M·ρ_M(k) < |ρ_Λ(k,ω)|} > 0. The English headline and formula say the same. Some of the commentary goes slightly further than the theorem. "Its distribution has no upper bound" and "no finite bound holds for every history" are fair readings, since the result implies the support is unbounded. "Its likely size stays tied to matter" restates clause (2), not Result. That is extra wording, not a different claim, so I count it as a match.
- **FROM_WILD: NO.**
  - Only clause (1) of the hypothesis is used: ρ_Λ = α·(N−V)/V almost surely, with α ≠ 0. Clauses (2) "comparable to ambient density" and (3) "changes sign" are never used, and those are where the physical content is. Once clause (1) holds, the result is just a property of the Poisson model the `World` axioms already assume.
  - That property is elementary. A Poisson variable gives positive weight to every n, so N_k can take any large value with positive probability, and so can any nonzero affine image of it. The proof is "choose a large cylinder, which has positive probability". The hypothesis only supplies a definition (ρ_Λ is a scaled Poisson variable) to plug in.
  - The W0 counterexample shows only that some link between ρ_Λ and the atom count is needed. It does not show the result is non-trivial.
  - The physics is empty. With V ~ 10^240 in Planck units, the tail events are absurdly improbable (Gaussian tails of order exp(−M²V·ρ_M²/2α²)). Positive probability for "Λ is 10^6 times matter" says nothing observable. The paper's useful content, that the typical size of Λ follows ρ_M, sits in clause (2), which this result does not touch.
  - Any Gaussian or Poisson noise model gives the same theorem, and so would any variable with unbounded support. The theorem does not depend on the causal-set mechanism specifically.
- **NOVELTY.** One web search ("everpresent Lambda causal set fluctuation distribution tail probability dark energy dominates matter Sorkin") found no source stating this result explicitly. It is implicit in the original model, though: ΔΛ ~ 1/√V comes from Poisson (approximately Gaussian) fluctuations, which have unbounded support. I would treat it as folklore, not a new finding.
- **Verdict:** not worth keeping.

Sources:
- [Everpresent Lambda (Ahmed, Dodelson, Greene, Sorkin), arXiv:astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
- [Cosmological Tests of Everpresent Λ, arXiv:1703.06265](https://arxiv.org/abs/1703.06265)
- [Fluctuations and Correlations in Causal Set Theory, arXiv:2407.03395](https://arxiv.org/pdf/2407.03395)
- [The causal set approach to quantum gravity, arXiv:1903.11544](https://arxiv.org/pdf/1903.11544)
- [arXiv:0710.1675](https://www.arxiv.org/pdf/0710.1675)
