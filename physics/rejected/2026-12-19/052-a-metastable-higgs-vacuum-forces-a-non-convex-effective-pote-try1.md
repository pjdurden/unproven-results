# A metastable Higgs vacuum forces a non-convex effective potential

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean)

## Result
In any world where the hypothesis holds, the Standard-Model effective potential `V`, extrapolated with no new physics, is not a convex function of the Higgs field.

Physically this is a surprising consequence. The exact 1PI effective potential of a quantum field theory, defined as a Legendre transform, is always convex. So if the vacuum is metastable, the RG-improved potential that describes the decay cannot be that exact convex object. Metastability alone forces the potential to bend back down somewhere: there must be a barrier between our vacuum and the deeper state.

## How it follows from the hypothesis
1. The first part of the hypothesis gives a field value `φ` where `V φ < V v`, so the potential has a state lower than our vacuum.
2. Suppose, for contradiction, that `V` is convex on all of ℝ.
3. The world's modelling assumption says `v` is a local minimum of `V`. For a convex function on a real vector space, any local minimum is a global minimum (Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ`). So `V v ≤ V ψ` for every `ψ`.
4. Taking `ψ = φ` gives `V v ≤ V φ`, which contradicts `V φ < V v`. So `V` is not convex.

## Why the hypothesis is needed
Every world already has a local minimum at `v`, and that alone does not rule out convexity. Take `V φ = (φ - 1)^2` with `v = 1`, `Γ = 0` and any subluminal wall speed. This is a valid world: `v` is the global minimum, so `stable_noDecay` holds with `Γ = 0`. Here `V` is convex, so the Result fails. The only thing that makes the Result true is the claim that a deeper vacuum exists.

```lean
/-- The Standard-Model effective potential cannot be convex: it must have a barrier. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.** The Lean result is a one-line convex-analysis fact. The physics story in the English is commentary that the formal statement doesn't support.

- **MATCH:** `Result` only says `¬ ConvexOn ℝ univ V`. The English claims more than that:
  - **"There must be a barrier."** `World` never assumes `V` is continuous, so being non-convex doesn't give a barrier between `v` and `φ`. A jump would do.
  - **The exact 1PI potential is convex, so the RG-improved potential "cannot be that exact object."** Nothing in the Lean refers to Legendre transforms or the 1PI potential. This is a physics remark added on top, not something that was proved.
  - **"Surprising consequence."** It isn't surprising. A local minimum that is not the global minimum rules out convexity by standard convex analysis.
- **FROM_WILD:** The proof uses only the conjunct "∃ φ, V φ < V v" plus the modelling assumption `v_localMin`. The wild content is never used: Γ > 0, the wall speed going to 1, and τ ≈ 10^139 yr. "Some lower state exists" is just the definition of metastability, not the surprising part of Andreassen–Frost–Schwartz. Once you have it, the result is the textbook fact that for convex functions every local minimum is global (Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ`). So the hypothesis is only used as a restatement, and the mathematics is already known.
- **NOVELTY:** It is standard in the literature that the perturbative or RG-improved potential is non-convex whenever the classical potential is, while the exact effective potential is convex. The Weinberg–Wu link between the imaginary part and a decay rate is also standard, and so is the use of the non-convex potential for metastability. Search: "effective potential convexity metastable vacuum Legendre transform non-convex RG-improved potential". Sources:
  - [Einhorn & Jones, hep-ph/0702295](https://arxiv.org/abs/hep-ph/0702295)
  - [Branchina & Faivre, hep-th/0503188](https://ar5iv.arxiv.org/html/hep-th/0503188)
  - [arXiv:1708.04305](https://arxiv.org/pdf/1708.04305)
  - [arXiv:0809.1338](https://arxiv.org/pdf/0809.1338)
  - [hep-ph/9806453](https://arxiv.org/pdf/hep-ph/9806453v1)
