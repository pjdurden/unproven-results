# Under a metastable Higgs vacuum, our survival so far was overwhelmingly likely but not guaranteed, and eventual decay is certain

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [052-under-a-metastable-higgs-vacuum-our-survival-so-far-was-over-try2.lean](052-under-a-metastable-higgs-vacuum-our-survival-so-far-was-over-try2.lean)

## Result
Take an observer at cosmic time T in flat spacetime (c = 1). Their past light cone has four-volume π T⁴/3. Bubbles nucleate at rate Γ per unit four-volume, so the chance that no true-vacuum bubble has formed in that region is

P(T) = exp(−Γ · π T⁴ / 3).

If the hypothesis holds, then for the present age of the universe, T₀ = 1.38 × 10¹⁰ yr:

1. P(T₀) > 1 − 10⁻⁵⁰⁰. Surviving until now was overwhelmingly likely.
2. P(T₀) < 1. Surviving until now was never guaranteed.
3. P(T) → 0 as T → ∞. Given enough time, a bubble inside the past light cone is certain.

So the fact that we exist today is no evidence against the claim. Under the claim, survival so far is a 1 − 10⁻⁵⁰⁰ event, and the same claim makes eventual decay certain.

## How it follows from the hypothesis
1. **Numerical gap (lemmas `gap_gen`, `vol_gap`).** Take any b ≥ 10. Then π(138 b⁸)⁴/3 · (b¹⁰⁰)⁵ = (π·138⁴/3) · (b³² (b¹⁰⁰)⁵), and (b¹³⁸)⁴ = b²⁰ · (b³² (b¹⁰⁰)⁵). Since π ≤ 4, π·138⁴/3 < 10²⁰ ≤ b²⁰. With b = 10, this shows that the four-volume of our past light cone times 10⁵⁰⁰ is less than (10¹³⁸)⁴.
2. **Expected bubble count today (lemma `key`).** Let x = Γ π T₀⁴/3. The hypothesis gives Γ > 0, (10¹³⁸)⁴ ≤ τ⁴ and Γ τ⁴ = 1. So x · 10⁵⁰⁰ < Γ (10¹³⁸)⁴ ≤ Γ τ⁴ = 1, which gives x < 10⁻⁵⁰⁰. Also x > 0, because Γ > 0 and the four-volume is positive.
3. **Survival bounds (lemma `surv_bounds`).** From 1 − x ≤ e^{−x} we get P(T₀) > 1 − 10⁻⁵⁰⁰. Since x > 0 and exp is strictly increasing, e^{−x} < e⁰ = 1.
4. **Eventual decay.** Γπ/3 > 0 and T⁴ → ∞, so Γ π T⁴/3 → ∞. Composing with e^{−y} → 0 gives P(T) → 0.

## Why the hypothesis is needed
Two separate parts of the claim do the work.

- **A positive tunnelling rate (Γ > 0)** gives P(T₀) < 1 and P(T) → 0. If the vacuum never tunnels (Γ = 0), then P(T) = 1 for every T and the result fails. The `needs` theorem uses such a world: it has a lower-energy state, but Γ = 0.
- **The 10¹³⁹-year lifetime scale** gives the 1 − 10⁻⁵⁰⁰ bound. If Γ were of order 1 yr⁻⁴, the vacuum would almost surely have decayed already.

Having a lower-energy state does not by itself give any of the three parts.

```lean
set_option maxRecDepth 100000

/-- Four-volume of the past light cone of an observer at time `T` in flat spacetime
(`c = 1`): `∫₀ᵀ (4π/3)(T - t)³ dt = π T⁴ / 3`, in yr⁴. -/
def lightConeVolume (T : ℝ) : ℝ := Real.pi * T ^ 4 / 3

/-- Probability that no true-vacuum bubble has nucleated in the past light cone of an
observer at time `T` (Poisson statistics with rate `Γ` per unit four-volume). -/
def survivalProb (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * lightConeVolume T))

/-- Present age of the universe, 1.38 × 10¹⁰ years. -/
def universeAge : ℝ := (138 : ℝ) * (10 : ℝ) ^ (8 : ℕ)

/-- Our survival to date is overwhelmingly likely (better than 1 - 10⁻⁵⁰⁰) yet not certain,
and survival becomes impossible over long enough times. -/
def Result (w : World) : Prop :=
  1 - 1 / ((10 : ℝ) ^ (100 : ℕ)) ^ 5 < survivalProb w universeAge ∧
  survivalProb w universeAge < 1 ∧
  Filter.Tendsto (survivalProb w) Filter.atTop (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three numbered claims match the three conjuncts of `Result`. The English also says "flat spacetime", which matches the light-cone volume πT⁴/3 used in the definition. One sentence goes further than `Result`: "the fact that we exist today is no evidence against the claim". Nothing in `Result` formalizes evidence or a likelihood ratio, so that line is just commentary. Read loosely, it is about the same as conjunct 1, so I'm leaving MATCH at YES. Two weaknesses are built into the definitions, though. First, the flat, non-expanding light cone ignores FRW cosmology. Second, the "4-volume τ⁴" definition of τ is a convention; the literature uses roughly 1/(ΓV_H) instead.
- **FROM_WILD.** The proof only uses two parts of the hypothesis:
  - Γ > 0. With Poisson statistics, Γ > 0 already gives P < 1 and P → 0. Those are textbook facts about exp(−Γ·V(T)) whenever V(T) → ∞.
  - Γτ⁴ = 1 with τ ≥ 10¹³⁸. This is just an upper bound on Γ. Comparing it with T₀⁴ ≈ 10⁴¹ gives the 10⁻⁵⁰⁰ margin, which is arithmetic on (10¹⁰)⁴ against (10¹³⁸)⁴.

  The wild physics never enters: the lower-energy state, the SM potential `V`, metastability, and the wall speed tending to c are all unused. The result is a restatement and unit conversion of "lifetime ≫ current age". The `needs` example (lower state but Γ = 0) confirms that only the bare rate number matters. If the hypothesis is replaced by "some Poisson process with rate Γ ∈ (0, 10⁻⁵⁵²]", the result still holds.
- **NOVELTY.** Integrating over the past light cone to get the probability that a decay bubble has already reached us is standard in the literature:
  - Degrassi et al. 2012 (arXiv:1205.6497) and the review arXiv:1403.6535 integrate over the past light cone.
  - Isidori–Ridolfi–Strumia 2001 uses the same approach.
  - Andreassen–Frost–Schwartz (arXiv:1707.08124, PRD 97 (2018)) quote the lifetime of 10¹³⁹ yr. "Survival so far is overwhelmingly likely given the lifetime" is the standard reading of that figure.
  - Note: the hypothesis's "2017" refers to the arXiv posting; the published version is PRD 97 (2018).

  Verdict: not worth keeping. It is a trivial consequence of a small rate parameter, not of the hypothesis's physical content.
- **Sources:** [arXiv:1403.6535](https://arxiv.org/pdf/1403.6535), [Harvard HETG news on the complete SM lifetime](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model), [arXiv:1604.06090](https://arxiv.org/pdf/1604.06090v2), [arXiv:1707.08124](https://arxiv.org/abs/1707.08124)
