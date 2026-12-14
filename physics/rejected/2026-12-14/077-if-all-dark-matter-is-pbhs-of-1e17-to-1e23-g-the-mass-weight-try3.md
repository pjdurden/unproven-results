# If all dark matter is PBHs of 1e17 to 1e23 g, the mass-weighted mean BH mass is between 1 and 250000.5 times the number-weighted mean

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-pbhs-of-1e17-to-1e23-g-the-mass-weight-try3.lean](077-if-all-dark-matter-is-pbhs-of-1e17-to-1e23-g-the-mass-weight-try3.lean)

## Result

Let n be the number density of black holes, n = ∫ dρ_PBH(M)/M. Let X = ∫ M dρ_PBH(M) be the first mass moment of the PBH density. Two mean masses describe the population:
- the number-weighted mean mass, M̄_N = ρ_DM/n
- the mass-weighted mean mass, M̄_ρ = X/ρ_DM

Then n·X/ρ_DM² = M̄_ρ/M̄_N. In every world satisfying the hypothesis:

ρ_DM² ≤ n·X ≤ ((10¹⁷ + 10²³)² / (4·10¹⁷·10²³)) · ρ_DM²,

so 1 ≤ M̄_ρ/M̄_N ≤ 250000.5000….

The window spans six decades of mass. Even so, the two ways of averaging the black-hole mass can never differ by more than a factor of about 2.5·10⁵. This matters in practice: lensing event counts scale with n, while the mass budget is set by ρ. The lower bound also says the black holes cannot be too few for the dark matter they make up.

## How it follows from the hypothesis

1. **No PBH density outside the window.** The hypothesis gives ρ_PBH([10¹⁷, 10²³]) = ρ_DM. Adding the complement gives ρ_DM + ρ_PBH(complement) = ρ_PBH(all) ≤ ρ_DM. Since ρ_DM is finite, the complement has measure zero (`compl_null`). So almost every M has 10¹⁷ ≤ M ≤ 10²³ (`ae_window`), and the total PBH density is exactly ρ_DM (`univ_eq`).
2. **Both moments are finite.** On the window, M ≤ 10²³ and 1/M ≤ 10⁻¹⁷. Integrating these bounds against a measure of total mass ρ_DM gives finite X and n (`lint_ne_top`, `X_ne_top`, `N_ne_top`).
3. **The integral splits linearly.** For p ≥ 0, ∫(M + p/M) dρ_PBH = X + p·n (`pbh_comb`).
4. **Kantorovich bound on each mass.** For a ≤ M ≤ b, (M − a)(b − M) ≥ 0. This gives M + ab/M ≤ a + b (`kant_point`). Integrating with step 3 gives X + ab·n ≤ (a + b)ρ_DM (`pbh_upper`).
5. **Cauchy-Schwarz bound on each mass.** For M > 0 and any t, (M − t)² ≥ 0 gives 2t ≤ M + t²/M (`cs_point`). Integrating gives 2tρ_DM ≤ X + t²n for every t (`pbh_lower`). Negative t is handled directly.
6. **Lower bound.** If n = 0, take t = (X + 1)/(2ρ_DM) in step 5. This gives X + 1 ≤ X, a contradiction. If n > 0, take t = ρ_DM/n. Then t²n ≤ X, so ρ_DM² = (t²n)·n ≤ n·X.
7. **Upper bound.** By AM-GM, 4ab·n·X = (X + ab·n)² − (X − ab·n)² ≤ (X + ab·n)². Step 4 bounds this by ((a + b)ρ_DM)², which gives the stated upper bound.

## Why the hypothesis is needed

`emptyWorld` is a valid World with ρ_DM = 1 and no black holes. There n = X = 0, so ρ_DM² ≤ n·X reads 1 ≤ 0, which is false. The hypothesis does two jobs:
- It puts all of ρ_DM into black holes, which drives the lower bound.
- It confines their masses to [10¹⁷, 10²³] g. This makes n and X finite and fixes the constant (a + b)²/(4ab) in the upper bound.

```lean
open MeasureTheory

/-- Number density of black holes (cm^-3): PBH density at mass `M` contributes `1/M` holes per gram. -/
def numberDensity (w : World) : ℝ :=
  (∫⁻ M, ENNReal.ofReal M⁻¹ ∂w.pbh).toReal

/-- First mass moment `∫ M dρ` (g^2 cm^-3); divided by the density it is the
mass-weighted mean black-hole mass. -/
def massMoment (w : World) : ℝ :=
  (∫⁻ M, ENNReal.ofReal M ∂w.pbh).toReal

/-- The ratio of mass-weighted to number-weighted mean BH mass,
`numberDensity * massMoment / ρDM^2`, lies between 1 and the Kantorovich
constant `(a+b)^2/(4ab)` of the window. -/
def Result (w : World) : Prop :=
  w.ρDM ^ 2 ≤ numberDensity w * massMoment w ∧
  numberDensity w * massMoment w ≤
    ((10 : ℝ) ^ 17 + (10 : ℝ) ^ 23) ^ 2 / (4 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 23) * w.ρDM ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean Result is the product form ρ_DM² ≤ n·X ≤ K·ρ_DM², where K = (10¹⁷+10²³)²/(4·10⁴⁰) = 250000.50000025. The English headline says the ratio is at most **250000.5**, which is a stronger claim than the Lean proves. It is also false. Put half the PBH number density at each end of the window: n·X/ρ² then equals K exactly, which is above 250000.5. The body text writes "250000.5000…", which is less wrong but still blurs the gap. The English also adds lensing and "too few black holes" commentary that the Result does not formalize. The difference is tiny, but the stated upper bound is wrong.
- **FROM_WILD:** The Result is the Kantorovich inequality, plus its Cauchy–Schwarz/Jensen lower bound E[M]·E[1/M] ≥ 1. It applies to any finite positive measure supported on [a,b] and normalized by its total mass. The physics claim (dark matter is PBHs) supplies only two things: support in [10¹⁷, 10²³] and total mass ρ_DM. Any population confined to that mass range gives the same inequality, whether PBHs, asteroids or anything else. Hawking evaporation, G, c and ħ play no role. The hypothesis is used only as a support constraint plus normalization, so it is decorative.
- **NOVELTY:** This is a textbook inequality. The factor-K spread between mass-weighted and number-weighted means for any population in a mass window is standard. Nothing here is specific to PBH physics.
- **Verdict:** Not worth keeping.

Sources:
- [Kantorovich inequality (Wikipedia)](https://www.Wikipedia.org/wiki/Kantorovich_inequality)
- [John D. Cook, "Expected value of X and 1/X"](https://www.johndcook.com/blog/2020/10/03/reciprocal-inequality/)
- [Revista Colombiana de Matemáticas, 1986 paper](https://revistas.unal.edu.co/index.php/recolma/article/download/33021/33047/122385)
- [Kyoto RIMS Kokyuroku (Tsukada–Takahasi)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0975-11.pdf)
- [Sharpening Jensen's Inequality (arXiv:1707.08644)](https://arxiv.org/pdf/1707.08644)
