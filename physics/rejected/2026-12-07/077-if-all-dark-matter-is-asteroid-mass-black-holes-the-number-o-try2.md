# If all dark matter is asteroid-mass black holes, the number of holes per unit volume is fixed to within a factor 10^6 and the total Hawking mass-loss rate is bounded

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-the-number-o-try2.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-the-number-o-try2.lean)

## Result

Let ρ be the dark-matter density. Two quantities of the black-hole population are defined from the mass distribution `pbh`:

- The **number density** of black holes is n = ∫ (1/M) d pbh(M). It is measured in holes per cm³, because `pbh` carries mass density.
- The **Hawking mass-loss rate** of the population is R = ∫ 1/(3 τ(M)) d pbh(M). In the model the lifetime is τ(M) = k M³, so a single hole loses mass at |dM/dt| = M/(3τ(M)). Integrating this over the number distribution dpbh/M gives R. It is the rate, in g cm⁻³ s⁻¹, at which the black-hole density turns into radiation.

Result states three bounds:

1. ρ / 10²³ g ≤ n
2. n ≤ ρ / 10¹⁷ g
3. R ≤ ρ / (3 τ(10¹⁷ g))

In words:
- The black holes cannot be arbitrarily rare or arbitrarily many. There is at least one hole per 10²³ g of dark matter and at most one per 10¹⁷ g.
- The whole dark-matter population loses mass to Hawking radiation at a fractional rate no faster than a single 10¹⁷ g hole does. τ comes from the model's photon-only lifetime formula.

## How it follows from the hypothesis

1. **The mass function sits on the window (`window_ae`).** Let S = [10¹⁷, 10²³]. The hypothesis says pbh(S) = ρ, which is finite. By `measure_compl`, pbh(Sᶜ) = pbh(univ) − pbh(S) ≤ ρ − ρ = 0, using `pbh_le_DM`. So almost every hole, weighted by mass, has M ∈ S. This step needs the "all of the dark matter" part of the claim: if PBHs were only a fraction of the dark matter, some of their mass could lie outside the window.
2. **Pointwise bounds on S.** For M ∈ S we have M > 0, so 1/10²³ ≤ 1/M ≤ 1/10¹⁷. The lifetime increases with M (`lifetime_mono`), so 1/(3τ(M)) ≤ 1/(3τ(10¹⁷)).
3. **Upper bounds (`lintegral_le_of_ae`).** If f ≤ c almost everywhere, then ∫ f ≤ c · pbh(univ) ≤ c · ρ. This gives bounds 2 and 3.
4. **Lower bound (`lintegral_ge_of_ae`).** In the other direction, c · ρ = c · pbh(S) ≤ c · pbh(univ) = ∫ c ≤ ∫ f. This uses the hypothesis again, through pbh(S) = ρ, and gives bound 1.
5. **Rearranging.** c · ρ is rewritten as ρ/10²³, ρ/10¹⁷ and ρ/(3τ(10¹⁷)).

## Why the hypothesis is needed

The lower bound on the number density holds only if the black holes really carry all of the dark matter. In `emptyWorld` there are no black holes and ρ = 1. There the number density is 0, which is below 10⁻²³, so Result fails.

The upper bounds also depend on the hypothesis. If black holes were only part of the dark matter, other surviving holes could lie below the window, for example at 10¹⁵ g. Those would push n above ρ/10¹⁷ and the evaporation rate above ρ/(3τ(10¹⁷)).

```lean
open MeasureTheory

/-- Number density of black holes (per cm^3): mass density divided by individual mass. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- Hawking mass-loss rate of the black-hole population (g cm^-3 s^-1): since the
lifetime scales as M^3, each hole loses mass at rate M / (3 * lifetime M), and summing
over the number distribution `pbh / M` gives this integral. -/
def hawkingLossRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / (3 * lifetime M)) ∂w.pbh

/-- At least one hole per 1e23 g of dark matter, at most one per 1e17 g, and the
population evaporates no faster (fractionally) than a single 1e17 g hole. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
  numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17) ∧
  hawkingLossRate w ≤ ENNReal.ofReal (w.ρDM / (3 * lifetime ((10 : ℝ) ^ 17)))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the number density lies between ρ/10²³ and ρ/10¹⁷, and the fractional Hawking loss rate is no faster than that of a single 10¹⁷ g hole. Result says exactly this. The rate formula M/(3τ) follows from τ ∝ M³, so the integrand ∫1/(3τ) d(pbh) is right. Calling the rate "bounded" undersells the bound slightly. It does not overclaim.
- **FROM_WILD.** The physics content of the hypothesis is not used. Only one fact is used: the mass measure has total ρ and is concentrated on [10¹⁷, 10²³]. After that, Result is the standard estimate that if m ≤ f ≤ M almost everywhere, then m·μ(X) ≤ ∫f dμ ≤ M·μ(X). With f = 1/M and f = 1/(3τ(M)) as decreasing functions, the bounds follow immediately.
  - Bounds 1 and 2 restate n = ρ/M, a textbook relation, for M at the two ends of the window.
  - Bound 3 restates the same thing using the fact that τ increases with M.
  - The "why the hypothesis is needed" section only shows that you need a measure concentrated on an interval. It says nothing new about whether dark matter is primordial black holes. Nothing about lensing, star capture, or any observable is derived.
  - The loss rate uses the model's photon-only lifetime formula. So bound 3 holds inside the model, but it is not a real physical limit.
  - This is decoration on a trivial integral inequality, so it is not worth keeping.
- **NOVELTY.** The window of about 10¹⁷–10²³ g, n = f·ρ_DM/M, and τ ∝ M³ are all standard in the reviews. The search did not turn up a source stating n = ρ_DM/M word for word, but the relation is elementary. These sources cover the rest:
  - [Carr et al., Primordial black holes review (2502.13332)](https://arxiv.org/pdf/2502.13332)
  - [How open is the asteroid-mass PBH window? (2403.03839)](https://arxiv.org/html/2403.03839v2)
  - [Updated constraints on asteroid-mass PBHs (1910.01285)](https://arxiv.org/pdf/1910.01285)
  - [Hawking signatures of PBHs transiting the Solar System (2506.14041)](https://arxiv.org/pdf/2506.14041)
  - [2102.06714](https://www.arxiv.org/pdf/2102.06714)
  - [2402.17823](https://www.arxiv.org/pdf/2402.17823)
  - [2406.09483](https://arxiv.org/pdf/2406.09483)
  - [2605.26204](https://arxiv.org/pdf/2605.26204.pdf)
- Search query used: "primordial black hole dark matter number density n = ρ_DM / M asteroid mass window 1e17 1e23 g Hawking evaporation".
