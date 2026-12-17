# A metastable Higgs potential is non-convex, its decay rate is below 10^-552 per yr^4, and the bubble wall accelerates forever

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [052-a-metastable-higgs-potential-is-non-convex-its-decay-rate-is-try1.lean](052-a-metastable-higgs-potential-is-non-convex-its-decay-rate-is-try1.lean)

## Result
In any World where the hypothesis holds:
1. The effective potential `V` is **not convex** on the whole field line. No convex (for example, purely quadratic-plus-quartic with positive coefficient) potential can describe the Standard Model extrapolated with no new physics.
2. The tunnelling rate is very small: `Γ · 10^552 ≤ 1`, i.e. `Γ ≤ 10^-552` bubbles per cubic light-year per year.
3. The bubble wall never reaches a top speed. For every time `t` there is a later-measured time `s` with `wallSpeed t < wallSpeed s`, so the wall keeps speeding up without ever settling at a maximum.

## How it follows from the hypothesis
1. The hypothesis gives a field value `φ` with `V φ < V v`. Suppose `V` were convex on `ℝ`. Our vacuum `v` is a local minimum, and a local minimum of a convex function is a global minimum (`IsMinOn.of_isLocalMin_of_convex_univ`). Then `V v ≤ V φ`, which is a contradiction. So `V` is not convex.
2. The hypothesis gives `τ` with `Γ τ^4 = 1` and `10^138 ≤ τ`. Raising both sides to the fourth power gives `10^552 = (10^138)^4 ≤ τ^4`. Since `Γ > 0`, this means `Γ · 10^552 ≤ Γ τ^4 = 1`.
3. Fix `t`. Causality gives `wallSpeed t < 1`, so `{x | wallSpeed t < x}` is a neighbourhood of `1`. Because `wallSpeed → 1` as time goes to infinity, the wall speed is eventually inside this set. `atTop` on `ℝ` is a nontrivial filter, so some `s` with `wallSpeed t < wallSpeed s` exists.

## Why the hypothesis is needed
Take the World with a constant potential `V = 0`, `Γ = 0` and a wall speed that is always 0. This satisfies every structural axiom: the constant potential is a local minimum, the vacuum is stable so `Γ = 0` is forced, and the wall is subluminal. A constant potential is convex, so conjunct 1 fails. (Conjunct 3 also fails here.) The non-convexity comes entirely from the claim that a lower state exists alongside our classically stable vacuum. The acceleration-forever statement comes from the claim that the wall tends to light speed.

```lean
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  w.Γ * (10 : ℝ) ^ 552 ≤ 1 ∧
  ∀ t : ℝ, ∃ s : ℝ, w.wallSpeed t < w.wallSpeed s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match fails in three places.**
  - Conjunct 3 says that for every `t` there is some `s` with `wallSpeed t < wallSpeed s`. It does not require `s > t`, so "a later-measured time" is not what was proved. It also gives no monotone acceleration: the speed can drop and rise again and still satisfy the formula. "Keeps speeding up" and "accelerates forever" overstate it. All it really says is that the speed never reaches its supremum.
  - Point 1 says no convex potential "can describe the Standard Model extrapolated with no new physics." That is a claim about physics. The Result only says one field `V` in the toy structure is non-convex.
  - The headline says the hypothesis gives "decay rate below 10^-552". That is just the assumed lifetime bound (`τ ≥ 10^138`) rewritten through `Γτ⁴ = 1`. Calling it a finding hides that.
- **The proof rests on standard maths and the modelling choices, not on anything wild.**
  - (1) If a point is a local minimum and some other point is lower, the function cannot be convex. This is textbook (in Mathlib as `IsMinOn.of_isLocalMin_of_convex_univ`). It would hold for any potential with a false vacuum and says nothing about the Higgs.
  - (2) Raise `10^138 ≤ τ` to the fourth power and substitute into the definition `Γτ⁴ = 1`. That is arithmetic on the hypothesis itself.
  - (3) If a function tends to 1 and is always below 1, it never attains its supremum. That follows from the limit plus the `wall_subluminal` axiom the authors built in, not from the physics.
  - Each conjunct restates or immediately follows from one hypothesis conjunct. The physical content (an RG-improved Standard Model potential, top mass, strong coupling, instanton calculation) plays no role. `V` is an arbitrary real function.
- **Novelty.** Metastability needs a non-convex potential with a lower true vacuum, which is the definition of a false vacuum. Γ and τ are related by definition, and the paper's own headline is the 10^139-year lifetime. Nothing here is new.
  - The arXiv v1 abstract text shows "10^161 years". The published Phys. Rev. D version gives 10^139. I couldn't verify the cause and am treating it as a version or extraction artifact.
  - Search: "Andreassen Frost Schwartz scale invariant instantons Standard Model vacuum lifetime 10^139 years".
- **Verdict: not worth keeping.** It is a dressed-up repackaging of the hypothesis. The English also overclaims "later" and "accelerates forever".

Sources:
- [arXiv 1707.08124](https://arxiv.org/abs/1707.08124v2)
- [arXiv v1](https://arxiv.org/abs/1707.08124v1)
- [INSPIRE copy](https://inspirehep.net/files/8e3cc76a81085ebf42d4f4d5868a4951)
- [Harvard HETG: The Complete Lifetime of the Standard Model](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
- [arXiv PDF](https://web3.arxiv.org/pdf/1707.08124)
