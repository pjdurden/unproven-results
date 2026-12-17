# A metastable vacuum with τ ≈ 10^139 yr: safe over cosmic history, near-certain decay by 10^150 yr

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [052-a-metastable-vacuum-with-10-139-yr-safe-over-cosmic-history-try2.lean](052-a-metastable-vacuum-with-10-139-yr-safe-over-cosmic-history-try2.lean)

## Result
Work in flat spacetime. Bubbles of true vacuum nucleate as a Poisson process with rate Γ per unit four-volume. A point survives to time T if no bubble nucleates inside its past light cone of depth T. That cone has four-volume (π/3)T⁴, so the survival probability is S(T) = exp(-Γ·(π/3)·T⁴). Every world that satisfies the hypothesis has both of these properties:

1. **Past safety:** for every look-back time T up to 1.4 × 10¹⁰ years, which covers the age of the universe, S(T) > 1 - 10⁻⁵⁰⁰.
2. **Future doom:** for every T ≥ 10¹⁵⁰ years, S(T) < 10⁻⁴⁰.

Both bounds come from the single window 10¹³⁸ ≤ τ ≤ 10¹⁴⁰. The upper end of the window forces decay. The lower end means no decay could have been seen so far.

## How it follows from the hypothesis
1. `pow4_le`: if 0 ≤ a ≤ b, then a⁴ ≤ b⁴. The proof squares twice.
2. `gamma_le`: τ ≥ 10¹³⁸ gives τ⁴ ≥ 10⁵⁵². With Γτ⁴ = 1 and Γ ≥ 0, this gives Γ·10⁵⁵² ≤ 1 (`mul_le_one_of`).
3. `gamma_ge`: τ ≤ 10¹⁴⁰ gives τ⁴ ≤ 10⁵⁶⁰. With Γτ⁴ = 1, this gives Γ·10⁵⁶⁰ ≥ 1 (`one_le_mul_of`). This is the step where a finite lifetime, and so actual decay, enters.
4. `pi_third_le` and `one_le_pi_third` give 1 ≤ π/3 ≤ 2. Then `cone_le` and `cone_ge` bound the cone volume above by 2T⁴ and below by T⁴.
5. `past_core`, `past_abs` and `past_safe`: write 10⁵⁵² as 10¹¹·10⁴¹·10⁵⁰⁰. For T ≤ 1.4·10¹⁰, the cone volume is at most 2·10⁴¹. A linear estimate gives Γ·V·10⁵⁰⁰ < 1, so Γ·V < 10⁻⁵⁰⁰. The bound exp(-x) ≥ 1 - x then gives the result.
6. `doom_core`, `doom_abs` and `future_doom`: for T ≥ 10¹⁵⁰, the cone volume is at least 10⁵⁶⁰·10⁴⁰. So Γ·V ≥ (Γ·10⁵⁶⁰)·10⁴⁰ ≥ 10⁴⁰. Since exp(y) ≥ 1 + y > 10⁴⁰, taking the inverse gives S(T) < 10⁻⁴⁰.
7. `main` puts steps 5 and 6 together.

## Why the hypothesis is needed
The future-doom bound needs a finite lifetime, which forces Γ ≥ 10⁻⁵⁶⁰. Take the toy world with Γ = 0, where the vacuum is stable. There S(T) = 1 for every T, so the second conjunct fails at T = 10¹⁵⁰; `needs` proves this. Past safety alone would also hold in a stable world. The content of the Result is the pair: the same lifetime window gives near-certain safety up to now and near-certain decay later.

```lean
/-- Four-volume of the past light cone of depth `T` in flat spacetime (c = 1): ∫₀ᵀ (4π/3) r³ dr = (π/3) T⁴. -/
def lightConeVol (T : ℝ) : ℝ := Real.pi / 3 * T ^ 4

/-- Poisson survival probability: no bubble nucleated in the past light cone of depth `T`. -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * lightConeVol T))

def Result (w : World) : Prop :=
  (∀ T : ℝ, 0 ≤ T → T ≤ 14 * 10 ^ 9 → 1 - 1 / (10 : ℝ) ^ 500 < survival w T) ∧
  (∀ T : ℝ, (10 : ℝ) ^ 150 ≤ T → survival w T < 1 / (10 : ℝ) ^ 40)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English accurately states both conjuncts of `Result`:
- Past safety: for 0 ≤ T ≤ 1.4·10¹⁰ yr, S(T) > 1 − 10⁻⁵⁰⁰.
- Future doom: for T ≥ 10¹⁵⁰ yr, S(T) < 10⁻⁴⁰.

The survival function S(T) = exp(−Γ·(π/3)T⁴) is spelled out explicitly in both. The headline "safe over cosmic history" is a bit loose, but it does not claim more than the Lean statement. One minor issue: `lightConeVol` is the inner integral with no explanation of why that particular four-volume is the right one (flat space, no expansion). The English admits this by saying "work in flat spacetime", so it does not overclaim.

**2. FROM_WILD: NO.** The Result uses only one conjunct of the Hypothesis: Γτ⁴ = 1 with 10¹³⁸ ≤ τ ≤ 10¹⁴⁰. Metastability (∃φ, V φ < V v), the wall speed tending to c, and the potential V are never used. Once you have that window, the proof is just arithmetic:
- Γ falls in [10⁻⁵⁶⁰, 10⁻⁵⁵²].
- The exponent Γ·V(T) is at most about 10⁻⁵¹¹ for T up to 1.4·10¹⁰.
- The exponent is at least 10⁴⁰ for T ≥ 10¹⁵⁰.
- Then exp(−x) ≥ 1 − x and exp(y) > y finish both bounds.

So this is not a physics consequence of false-vacuum decay. It is a numerical unpacking of the lifetime figure, which is itself defined by Γτ⁴ = 1, combined with a Poisson model that `Result` brings in as a definition. The past-safety half would hold even if Γ were zero, as the submission admits.

The "needs" argument only shows that Γ > 0 is required. That is decorative: any world with a lifetime of 10¹³⁹ yr trivially survives 10¹⁰ yr and is gone by 10¹⁵⁰ yr. The margins are huge (hundreds of orders of magnitude), so nothing delicate depends on the window. In short, this is a restatement of "τ ≈ 10¹³⁹ yr ≫ 1.4·10¹⁰ yr" plus exp(−(T/τ)⁴).

**3. NOVELTY: KNOWN.** Treating nucleation as a Poisson process in the past light-cone four-volume, with survival exp(−Γ·V₄), is textbook material (Coleman, and Guth–Weinberg). The AFS paper defines the lifetime this way and draws the same "safe so far, doomed eventually" conclusion.

One more point: a later arXiv version of AFS appears to quote 10¹⁶¹ yr instead of 10¹³⁹ yr. If so, the hypothesis's own window [10¹³⁸, 10¹⁴⁰] may be off for the current central value, which further weakens the case for keeping this.

Searches: AFS lifetime 10¹³⁹ / past-light-cone four-volume.
- [arXiv 1707.08124](https://arxiv.org/abs/1707.08124)
- [arXiv v2](https://arxiv.org/abs/1707.08124v2)
- [ar5iv HTML](https://ar5iv.arxiv.org/html/1707.08124)
- [Harvard HETG news](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
- [PRL 117, 231601 (related AFS paper)](https://link.aps.org/accepted/10.1103/PhysRevLett.117.231601)

Verdict: not worth keeping.
