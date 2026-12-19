# A metastable Higgs vacuum forces a non-convex potential with a barrier toward every deeper state

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-with-try3.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-with-try3.lean)

## Result
If the electroweak vacuum is metastable, the Standard-Model effective Higgs potential V cannot be convex. There are two parts.

1. V is not convex on the whole field line.
2. Take any field value φ where the potential is lower than in our vacuum. Then V is not convex even on the segment between our vacuum v and φ. So the failure of convexity, which is the barrier the tunnelling has to cross, always lies between our vacuum and each deeper state. It is never only off to one side.

Why this matters: the exact quantum effective potential, the Legendre transform of the generating functional, is always convex. So a metastable vacuum can only be described by the non-convex perturbative or RG-improved potential. That is the object the decay calculation actually uses. It is not the exact effective potential.

## How it follows from the hypothesis
1. From `Hypothesis w`, take the wild part: there is a field value φ with `V φ < V v`.
2. Our vacuum is a local minimum (`v_localMin`). Mathlib's convex-extremum theorem `IsMinOn.of_isLocalMin_of_convex_univ` says that a local minimum of a function convex on all of ℝ is a global minimum. If V were convex we would get `V v ≤ V φ`, which contradicts step 1. So V is not convex on ℝ.
3. For a lower state ψ, restrict the local minimum to the segment `[v, ψ]` with `IsLocalMin.on`. The point v lies in that segment.
4. Suppose V were convex on `[v, ψ]`. Then `IsMinOn.of_isLocalMinOn_of_convexOn` makes v the minimum of V on the whole segment. Since ψ is also in the segment, `V v ≤ V ψ`. This contradicts `V ψ < V v`.

## Why the hypothesis is needed
Take a world with a flat potential V ≡ 0, vacuum v = 1, Γ = 0, and a subluminal wall speed that tends to 1. All the World axioms hold: a constant is a local minimum, and the vacuum is stable so it does not decay. But V is convex, so Result fails. The proof uses exactly the wild part, the existence of a state below our vacuum, combined with our vacuum being a local minimum. A world with no lower state can have a convex potential.

```lean
/-- A metastable vacuum forces non-convexity: the effective potential is not convex on the
field line, and not even convex on the segment from our vacuum to any lower-energy state
(the barrier sits between them). -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ φ : ℝ, w.V φ < w.V w.v → ¬ ConvexOn ℝ (Set.uIcc w.v φ) w.V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result has two parts: V is not convex on ℝ, and V is not convex on uIcc(v, φ) for any φ with V φ < V v. The English says the same two things. The extra paragraph about the exact effective potential is commentary and claims nothing beyond Result. One caveat: V is an arbitrary function ℝ→ℝ, so calling it "the Standard-Model effective Higgs potential" is only a label. Nothing in the theorem depends on SM physics.
- **From wild: no.** The proof only uses two facts. Our vacuum is a local minimum, which is a modelling axiom. Some state lies below it, which is just the definition of "metastable." Everything else is the textbook fact that a local minimum of a convex function is its global minimum, applied to ℝ and to a segment. In other words, Result says "a local but not global minimum implies non-convexity, also on the segment between the two points." That restates metastability. None of the parts that make the hypothesis wild are used: Γ > 0, the wall reaching light speed, the 10^139-year lifetime, the top-mass and strong-coupling dependence. The no-lower-state counterexample only shows that the definition of metastability is needed, not that any physics is.
- **Novelty: known.** That a local minimum of a convex function is global is standard convex analysis, and Mathlib already has it (`IsMinOn.of_isLocalMin_of_convex_univ`). The physics point is also standard. The exact effective potential is a Legendre transform and therefore convex. The perturbative or RG-improved potential is not convex in theories with metastable vacua, and that non-convex potential is what decay calculations use. Weinberg and Wu (1987) is the classic reference; it is cited in Einhorn's review, the cosmic phase-transition review, and arXiv:1510.07613.
- **Verdict:** Not worth keeping. It is a restatement of the definition plus a known lemma, with no dependence on the actual physics claim.

Searches: one standard web search, "metastable vacuum effective potential non-convex exact effective potential convex Weinberg Wu". I worked from the result excerpts and did not open the full papers. Sources:
- [Einhorn review, hep-ph/0702295](https://arxiv.org/pdf/hep-ph/0702295v1)
- [Effective potential and vacuum stability, 0802.4423](https://arxiv.org/pdf/0802.4423)
- [Non-convex false-vacuum effective action, 1510.07613](https://arxiv.org/pdf/1510.07613.pdf)
- [Cosmic phase transitions review, 1811.01948](https://arxiv.org/pdf/1811.01948)
- [Weinberg, vacuum decay with radiative symmetry breaking, hep-ph/9211314](https://web3.arxiv.org/pdf/hep-ph/9211314)
- [Branchina et al., 1603.01540](https://arxiv.org/pdf/1603.01540v2)
