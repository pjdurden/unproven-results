# A metastable vacuum is doomed with probability 1, yet survives the cosmic age with probability at least 1 - 10^-500, and its wall's Lorentz factor grows without bound

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [052-a-metastable-vacuum-is-doomed-with-probability-1-yet-survive-try3.lean](052-a-metastable-vacuum-is-doomed-with-probability-1-yet-survive-try3.lean)

## Result

Bubble nucleation is modelled as a Poisson process with rate Γ per unit four-volume. In this model, the probability that no bubble appears in a four-volume T⁴ is `survival(T) = exp(-Γ T⁴)`. The wall's Lorentz factor is `γ(t) = 1/√(1 - v(t)²)`, where v is the wall speed. Every world that satisfies the hypothesis has all three of these properties:

1. **Decay is almost sure.** The survival probability tends to 0 as T → ∞. This is stronger than saying the expected number of bubbles reaches one.
2. **We should not have noticed yet.** Over a cosmic age of 1.4 × 10¹⁰ years, the survival probability is at least 1 - 10⁻⁵⁰⁰. So the fact that we are still here is no evidence against metastability.
3. **The wall becomes ultra-relativistic.** The wall speed is below 1 at every moment, but its Lorentz factor still grows without bound.

## How it follows from the hypothesis

1. Since Γ > 0 and T⁴ → ∞, Γ·T⁴ → ∞. Then -(Γ·T⁴) → -∞, and exp → 0 at -∞, so survival(T) → 0 (`survival_tendsto`).
2. Γ·τ⁴ = 1 and τ ≥ 10¹³⁸. Because the fourth power is monotone, Γ·(10¹³⁸)⁴ ≤ Γ·τ⁴ = 1 (`gamma_small`).
3. (1.4·10¹⁰)⁴ ≤ 10⁴¹, and 10⁴¹·10⁵⁰⁰ = 10⁵⁴¹ ≤ 10⁵⁵² = (10¹³⁸)⁴. Combined with step 2, this gives Γ·(1.4·10¹⁰)⁴ ≤ 10⁻⁵⁰⁰. Then exp(x) ≥ 1 + x gives survival ≥ 1 - 10⁻⁵⁰⁰ (`survival_age`).
4. Since v → 1, continuity gives √(1 - v²) → 0. Because 0 ≤ v < 1, √(1 - v²) > 0 at every time. Given M, eventually √(1 - v²) < 1/(|M| + 1), and then γ > |M| + 1 ≥ M (`wallGamma_tendsto`).
5. `main` combines steps 1, 3 and 4.

## Why the hypothesis is needed

Take the same World data but set the nucleation rate to Γ = 0. This is allowed because the structure only forces Γ = 0 when the vacuum is a global minimum; the converse is not required. Then survival(T) = 1 for every T, so it does not tend to 0 and Result fails (`needs`). Each clause uses a different part of the wild claim:
- Clause 1 needs Γ > 0.
- Clause 2 needs the lifetime bound τ ≥ 10¹³⁸.
- Clause 3 needs walls that approach light speed. Being subluminal alone would allow a speed of 1/2 forever.

```lean
/-- Poisson probability that no true-vacuum bubble nucleated in a four-volume `T^4`. -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Lorentz factor of the bubble wall at time `t` after nucleation. -/
def wallGamma (w : World) (t : ℝ) : ℝ := 1 / Real.sqrt (1 - w.wallSpeed t ^ 2)

/-- Age of the Universe, 1.4 × 10^10 years. -/
def cosmicAge : ℝ := 14 * 10 ^ 9

def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  1 - 1 / (10 : ℝ) ^ 500 ≤ survival w cosmicAge ∧
  Filter.Tendsto (wallGamma w) Filter.atTop Filter.atTop
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three English claims are the three conjuncts of `Result`: survival tends to 0, survival over the cosmic age is at least 1 − 10⁻⁵⁰⁰, and the wall's Lorentz factor grows without bound. "Doomed with probability 1" only means survival → 0 inside the Poisson model, and the English says so. The bound is in fact loose: Γ ≤ 10⁻⁵⁵² and T⁴ ≈ 3.8·10⁴⁰, so ΓT⁴ ≲ 10⁻⁵¹¹. The aside about "no evidence against metastability" is interpretation, not a formal claim, but it doesn't overreach.
- **FROM_WILD = NO.** Every clause is a direct calculus or arithmetic consequence of numbers that `Hypothesis` simply states. None of it depends on the physics of the wild claim.
  - Clause 1 uses only `0 < Γ`, then exp(−ΓT⁴) → 0. Any positive Poisson rate gives this. It is the definition of an unstable state, not a fact about the Standard Model.
  - Clause 2 is arithmetic. It plugs in the stated τ ∈ [10¹³⁸, 10¹⁴⁰] and Γ = τ⁻⁴ and compares with 1.4·10¹⁰. The physics result, a lifetime of about 10¹³⁹ years from the SM potential, is assumed as a number, not derived.
  - Clause 3 is just the definition of γ with v → 1 and v < 1. The ultra-relativistic wall is assumed (`Tendsto wallSpeed atTop (nhds 1)`) and then restated as γ → ∞.
  - The potential `V`, the "lower minimum exists" clause and the local-minimum structure are never used in proving `Result`. They are decorative.
  - The `needs` counterexample (Γ = 0) only shows that `Result` needs Γ > 0. A positive rate is the generic "metastable" label, not the wild SM-specific content. The toy model in `sat` also shows the hypothesis has no SM content: a quartic, a chosen Γ and a chosen wall profile.
  - Overall, this restates the hypothesis's own numbers through exp, monotonicity of x⁴ and 1/√(1−v²).
- **NOVELTY = KNOWN.** All three points are textbook consequences in the vacuum-decay literature:
  - Survival is P = exp(−Γ·V₄), from Coleman/Callan-Coleman onward.
  - A lifetime of 10¹³⁹ years ≫ 10¹⁰ years means survival so far is overwhelmingly likely. This is the standard reason given for calling the electroweak vacuum "metastable" rather than "unstable".
  - Bubble walls accelerate to v → c with γ → ∞. This is Coleman's 1977 result: the wall follows a hyperbola, so γ grows without bound.
  - Search: "vacuum decay survival probability exp(-Γ T^4) age of universe Andreassen Frost Schwartz lifetime 10^139 bubble wall Lorentz factor". It confirmed the 10¹³⁹-year lifetime in 1707.08124 and the survival-probability definition of Γ in 1604.06090. It also found the lifetime-vs-age comparison done in 1812.04644.

**Verdict:** not worth keeping. It's a correct but trivial unpacking of its own assumptions.

Sources:
- [Andreassen, Frost, Schwartz, arXiv:1707.08124](https://web3.arxiv.org/pdf/1707.08124)
- [Andreassen, Farhi, Frost, Schwartz, arXiv:1604.06090](https://arxiv.org/abs/1604.06090v2)
- [arXiv:1812.04644 (vacuum stability vs age of universe)](https://arxiv.org/pdf/1812.04644)
- [arXiv:1306.4551](https://arxiv.org/pdf/1306.4551)
