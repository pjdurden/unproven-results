# A metastable Higgs vacuum forces a non-convex potential and at most a 10^-500 chance that a bubble has already formed

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try1.lean)

## Result
Suppose the Standard Model Higgs potential, run with no new physics, describes a metastable vacuum whose lifetime is about 10^139 years. Then two things follow:

1. **The potential is not convex.** The effective potential V is not a convex function of the field value. No convex potential could describe this vacuum, however it is chosen.
2. **A bubble in our past light cone so far is possible but extremely unlikely.** Take a four-volume of about T^4, with T = 1.4 × 10^10 years, a little more than the age of the universe. The expected number of true-vacuum bubbles nucleated in it, Γ·T^4, is strictly positive and at most 10^-500. Decay is a real possibility, yet the chance that it has already started inside our past light cone is below 10^-500.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). The World structure says v is a local minimum of V.
2. Mathlib proves that for a convex function on ℝ, a local minimum is a global minimum (`IsMinOn.of_isLocalMin_of_convex_univ`). If V were convex, then V(v) ≤ V(φ), which contradicts step 1. So V is not convex.
3. The hypothesis gives Γ > 0, so Γ·T^4 > 0.
4. The hypothesis gives τ with Γτ^4 = 1 and τ ≥ 10^138. Since Γ ≥ 0, this gives Γ·(10^138)^4 ≤ Γτ^4 = 1.
5. T^4 = 38416 · 10^36 ≤ 10^41. Also (10^138)^4 = 10^552 = 10^41 · 10^500 · 10^11, and 10^11 ≥ 1. So T^4 · 10^500 ≤ (10^138)^4. Multiplying by Γ ≥ 0 and using step 4 gives Γ·T^4·10^500 ≤ 1. That is, Γ·T^4 ≤ 10^-500.

## Why the hypothesis is needed
Some worlds satisfy every modelling assumption but have Γ = 0. One example uses the same toy potential and wall-speed profile as `notAlways`. In such a world the expected bubble count is exactly 0, so the strict positivity in the Result fails. The non-convexity also depends on the wild claim: if no lower state exists, a convex potential is fully consistent with the World structure.

```lean
/-- A four-volume scale slightly larger than the age of the universe, in years: 1.4 × 10^10. -/
def ageScale : ℝ := 14 * 10 ^ 9

def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  0 < w.Γ * ageScale ^ 4 ∧
  w.Γ * ageScale ^ 4 ≤ 1 / (10 : ℝ) ^ 500
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English follows Result closely. Two small overreaches:
  - It calls Γ·T⁴ a "chance," but it is an expected bubble count. For small numbers this is close to a probability, so it is acceptable.
  - "No convex potential could describe this vacuum" goes a little past Result. It holds only for the given V with its local minimum at v. Still, it is a fair reading.
- **FROM_WILD: NO.** Both parts are trivial once the hypothesis is assumed.
  - **Non-convexity.** This uses a textbook fact: for a convex function, a local minimum is a global minimum. Combine that with "a lower state exists" from the hypothesis and v being a local minimum, and non-convexity follows. That is only a reformulation of the hypothesis's first conjunct ("there is a lower-energy state"). No Higgs or Standard Model physics is involved.
  - **Γ·T⁴ > 0.** This is just Γ > 0 restated.
  - **Γ·T⁴ ≤ 10⁻⁵⁰⁰.** This is a unit conversion. From Γτ⁴ = 1 with τ ≥ 10¹³⁸, Γ ≤ 10⁻⁵⁵². Multiplying by T⁴ ≈ 4×10⁴⁰ gives about 10⁻⁵¹¹. The bound comes from arithmetic on the stated lifetime, which is a special case of the hypothesis itself. Nothing beyond the number 10¹³⁹ is used, so the wild content adds no new constraint.
  - The convexity part and the arithmetic part are also unrelated, so combining them adds nothing.
- **NOVELTY: KNOWN.**
  - **Bubble count.** The literature defines the vacuum lifetime by when the chance of a bubble having nucleated in the past light cone becomes of order one. A negligible chance of decay in our past light cone is therefore built into the definition. Degrassi et al. 2013 (arXiv:1307.3536) explicitly computes the probability that the vacuum has already decayed in our past light cone.
  - **Non-convexity.** A metastable potential being non-convex is standard textbook material.
- **Modelling issues to flag.**
  - Using Γτ⁴ = 1 with a flat four-volume ignores the cosmological expansion that the literature includes.
  - The search results disagree on the headline number: one copy of the abstract of 1707.08124 gives 10¹⁶¹ years and another gives 10¹³⁹ years. The 10⁻⁵⁰⁰ bound depends on which figure is right, though the conclusion holds either way.
- **Verdict:** not worth keeping. This is a restatement of the hypothesis plus arithmetic and a textbook convexity fact.

Sources:
- [arXiv:1707.08124 (Andreassen–Frost–Schwartz)](https://web3.arxiv.org/pdf/1707.08124)
- [INSPIRE copy](https://inspirehep.net/files/8e3cc76a81085ebf42d4f4d5868a4951)
- [arXiv:1307.3536 (Degrassi et al., Investigating the near-criticality of the Higgs boson)](https://arxiv.org/pdf/1307.3536)
- [arXiv:2503.03825 (Higgs near-criticality at future colliders)](https://arxiv.org/pdf/2503.03825)
