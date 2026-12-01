# A metastable Higgs vacuum means certain decay, less than a 10^-500 chance of decay within 14 Gyr, and no even odds of decay before 10^137 years

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-means-certain-decay-less-than-a-10-try2.lean](052-a-metastable-higgs-vacuum-means-certain-decay-less-than-a-10-try2.lean)

## Result
Define survival as the probability that no bubble has nucleated in a four-volume of size T⁴. That is S(T) = exp(-Γ T⁴). If the Andreassen–Frost–Schwartz picture is right, three things follow:

1. **Our light cone has almost certainly not decayed yet.** Over a cosmic age of 14 × 10⁹ years, survival is strictly below 1 and above 1 − 10⁻⁵⁰⁰.
2. **Even odds take an extremely long time.** If T ≥ 0 and S(T) ≤ 1/2, then T is at least 10¹³⁷ years.
3. **Decay is still certain.** S(T) → 0 as T → ∞.

## How it follows from the hypothesis
1. **Upper bound on Γ** (`gamma_bounds`). The hypothesis gives Γ > 0 and some τ > 0 with Γ τ⁴ = 1 and τ ≥ 10¹³⁸. So (10¹³⁸)⁴ ≤ τ⁴, and therefore Γ · (10¹³⁸)⁴ ≤ 1.
2. **Exact rewriting of the large power** (`split1`, `split2`). Exponent arithmetic gives:
   - (10¹³⁸)⁴ = 10⁴¹ · 10⁵⁰⁰ · 10¹¹
   - (10¹³⁸)⁴ = (10¹³⁷)⁴ · 10⁴
   
   This turns step 1 into the two bounds Γ · (10⁴¹ · Q · 10¹¹) ≤ 1 and Γ · (M⁴ · 10⁴) ≤ 1, where Q = 10⁵⁰⁰ and M = 10¹³⁷.
3. **Tiny chance of decay so far** (`age_generic`, `surv_lo`, inside `core`).
   - Since age⁴ ≤ 10⁴¹, we get Γ · age⁴ · Q ≤ 10⁴¹ ΓQ < 10⁵² ΓQ ≤ 1. The strict step uses Γ > 0.
   - So Γ · age⁴ < 1/Q. Then 1 − x ≤ e^{−x} gives S(age) > 1 − 1/Q.
   - Since Γ · age⁴ > 0, S(age) < e⁰ = 1.
4. **Lower bound on the time to even odds** (`half_generic`, inside `core`). Suppose 0 ≤ T < M.
   - Then Γ T⁴ < Γ M⁴ ≤ 10⁻⁴.
   - So e^{−ΓT⁴} ≥ 1 − ΓT⁴ > 1/2, which contradicts S(T) ≤ 1/2.
5. **Certain decay** (inside `core`). Since Γ > 0, Γ T⁴ → ∞, and exp(−x) → 0 as x → ∞. So S(T) → 0.
6. **Assembly** (`main`). The facts are proved for abstract Γ, Q, M and age. They are then applied to Q = 10⁵⁰⁰, M = 10¹³⁷ and age = 14 × 10⁹ years.

## Why the hypothesis is needed
Take the same toy world with Γ = 0, which `World` allows: nothing tunnels. Then S ≡ 1, so survival over 14 Gyr is not below 1 and S never tends to 0. Result fails in that world.

Each part of the result rests on a different part of the claim:
- The strict positivity Γ > 0 gives certain decay and the strict bound below 1.
- The lifetime of about 10¹³⁹ years, which is the quantitative core of the claim, gives the 10⁻⁵⁰⁰ bound and the 10¹³⁷-year bound.

None of the modelling fields of `World` supply these.

```lean
/-- Present cosmic age, rounded up, in years. -/
def ageYears : ℝ := 14 * 10 ^ 9

/-- Probability that no true-vacuum bubble nucleates in a four-volume `T ^ 4`
(Poisson statistics with rate `Γ`). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

def Result (w : World) : Prop :=
  (1 - 1 / (10 : ℝ) ^ 500 < survival w ageYears ∧ survival w ageYears < 1) ∧
  (∀ T : ℝ, 0 ≤ T → survival w T ≤ 1 / 2 → (10 : ℝ) ^ 137 ≤ T) ∧
  Filter.Tendsto (survival w) Filter.atTop (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says the same three things as Result: survival over 14 Gyr is strictly between 1 − 10⁻⁵⁰⁰ and 1; reaching S ≤ 1/2 takes at least 10¹³⁷ yr; and S(T) → 0. One small gap: "less than a 10⁻⁵⁰⁰ chance" leaves out that the chance is strictly positive, but Result does include that. It doesn't overclaim.
- **FROM_WILD: NO.** Result only unpacks the hypothesis's own definition of lifetime, Γτ⁴ = 1 with τ ∈ [10¹³⁸, 10¹⁴⁰]. Survival is defined as S(T) = exp(−ΓT⁴) = exp(−(T/τ)⁴), which is Poisson survival with the hypothesis's own τ. After that, every clause is basic arithmetic on that τ:
  - (14×10⁹ / 10¹³⁸)⁴ ≈ 10⁻⁵¹⁵ < 10⁻⁵⁰⁰.
  - S = 1/2 needs T ≈ τ·(ln 2)^{1/4} ≥ 10¹³⁷.
  - S → 0 because Γ > 0.

  The parts of the hypothesis that are actually wild are never used: the lower-energy state, the tunnelling mechanism and the bubble wall reaching light speed. Only the number τ and Γ > 0 are used. It is a restatement or special case of "lifetime ≈ 10¹³⁹ yr" plus the exp(−ΓV₄) survival law, which is standard (Coleman / Callan–Coleman). The 10¹³⁷ bound is also deliberately loose: the real value is about 0.9τ. The physics also makes it less interesting. The paper's 95% confidence lower bound is only about 10⁵⁸ yr, so the 10⁻⁵⁰⁰ figure is just the central value pushed through a fourth power. It doesn't add any physical robustness.
- **NOVELTY: KNOWN.** AFS themselves define the lifetime through Γ·τ⁴ ~ 1, meaning one expected bubble in a past light-cone four-volume. The vacuum-stability literature routinely says that the chance our past light cone has already decayed is negligibly small (exp(−ΓV₄)). The specific numbers here follow directly from the published 10¹³⁹-yr figure.
- **Searches:** I ran one: "Andreassen Frost Schwartz scale invariant instantons vacuum lifetime 10^139 years probability decay past light cone". It confirmed the 10¹³⁹-yr lifetime, the >10⁵⁸-yr bound at 95% confidence, and that the uncertainty comes from m_t, α_s and electroweak thresholds. It didn't turn up a source that states the light-cone survival probability explicitly. That part comes from my knowledge of the standard literature, not from this search.
- **Verdict:** Not worth keeping. It's decorative use of the hypothesis's own lifetime number, with nothing new.

Sources:
- [arXiv:1707.08124 (abs)](https://arxiv.org/abs/1707.08124v2)
- [ar5iv HTML of 1707.08124](https://ar5iv.arxiv.org/html/1707.08124)
- [Harvard HETG: The Complete Lifetime of the Standard Model](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
- [Andreassen–Frost–Schwartz, Direct Approach to Quantum Tunneling (PRL 117, 231601)](https://link.aps.org/accepted/10.1103/PhysRevLett.117.231601)
