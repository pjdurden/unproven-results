# If all dark matter is asteroid-mass PBHs, none of it is lost for 10^25 s and all of it is gone within 10^45 s

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-pbhs-none-of-it-is-lost-try3.lean](077-if-all-dark-matter-is-asteroid-mass-pbhs-none-of-it-is-lost-try3.lean)

## Result
Within the World model, if all dark matter is primordial black holes of 10^17 to 10^23 g, then dark matter is unstable and its decay time is tightly bounded. A hole whose present mass is M disappears completely after the Hawking lifetime τ(M) = 5120πG²M³/(ħc⁴). Dark matter that is not in black holes is treated as stable. Define the dark matter left at a future time t as:

(non-PBH dark matter) + (PBH mass in holes with τ(M) > t).

With this definition:
- At t = 10^25 s from now (about 2×10^7 times the present age of the universe), all of the dark-matter density ρ_DM is still present.
- At t = 10^45 s from now (about 3×10^37 years), the dark matter left is exactly zero.

So the whole cosmic dark-matter content is guaranteed to survive for at least 10^25 s and then vanish completely within 10^45 s. Under ordinary particle dark matter, or PBHs heavier than the window, dark matter would never disappear. Under lighter surviving PBHs it would disappear too early.

## How it follows from the hypothesis
1. **Lower lifetime bound** (`lifetime_lower`). For M ≥ 10^17 g, τ(M) > 10^25 s. The proof bounds M³ ≥ 10^51 by multiplying three inequalities and uses π > 3. The exact value is about 8.4×10^25 s.
2. **Upper lifetime bound** (`lifetime_upper`). For 0 ≤ M ≤ 10^23 g, τ(M) ≤ 10^45 s. The proof uses M³ ≤ 10^69 and π ≤ 4. The exact value is about 8.4×10^43 s.
3. **No non-PBH dark matter.** The hypothesis gives full mass ρ_DM on the window. Monotonicity and `pbh_le_DM` then give total PBH mass = ρ_DM, so the non-PBH part ρ_DM − pbh(ℝ) is 0.
4. **Survival to 10^25 s.** By step 1, the window lies inside {τ > 10^25}. So the PBH mass alive at 10^25 s is at least ρ_DM (from the window) and at most the total, ρ_DM.
5. **Extinction by 10^45 s.** By step 2, {τ > 10^45} lies outside the window. The complement of the window has measure total − window = ρ_DM − ρ_DM = 0. So nothing is alive at 10^45 s, and together with step 3 the dark matter left is 0.

## Why the hypothesis is needed
The theorem `needs` builds `lightWorld`: all dark matter is in 10^15 g black holes. This is a legal World, because τ(10^15 g) ≈ 8×10^19 s exceeds the age of the universe, so these holes survive today. But τ(10^15 g) ≤ 10^25 s, so all of this dark matter is gone by 10^25 s and the first clause fails.

Other worlds also break the Result:
- Stable non-black-hole dark matter breaks the second clause.
- PBHs of 10^25 g break the second clause.

So the result depends on all three parts of the claim: the dark matter is entirely PBHs, the masses are not below 10^17 g, and the masses are not above 10^23 g.

```lean
open MeasureTheory

/-- Dark matter still present a time `t` (s) from now: the non-PBH part (taken as
stable) plus the PBH mass held in holes whose remaining Hawking lifetime exceeds `t`. -/
def darkMatterLeft (w : World) (t : ℝ) : ENNReal :=
  (ENNReal.ofReal w.ρDM - w.pbh Set.univ) + w.pbh {M : ℝ | t < lifetime M}

/-- All dark matter survives for 1e25 s, and none of it survives 1e45 s. -/
def Result (w : World) : Prop :=
  darkMatterLeft w ((10 : ℝ) ^ 25) = ENNReal.ofReal w.ρDM ∧
  darkMatterLeft w ((10 : ℝ) ^ 45) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** I accept that the English matches Result, with minor caveats. Result checks only two times, t = 10^25 s and t = 10^45 s. `darkMatterLeft` decreases as t grows, so "none lost for 10^25 s" and "all gone within 10^45 s" are fair readings. Two parts of the English go beyond what Result proves. "Tightly bounded" overstates it, because the window is 20 orders of magnitude wide. The remarks about particle dark matter and other mass windows are commentary, not anything Result says.
- **The result doesn't come from the wild part.** Result is the hypothesis's mass window rewritten as a lifetime window. The model's lifetime τ ∝ M³ goes up with mass, so [10^17, 10^23] g becomes roughly [8×10^25, 8×10^43] s, and both ends are then loosened to powers of ten. The new step is just plugging the two window endpoints into a monotone formula. The "all of it" clause only removes the non-PBH term. Nothing depends on dark matter actually being PBHs beyond the hypothesis stating it.
- **The modelling choice does the real work, and it is physically wrong.** 5120πG²M³/(ħc⁴) is the textbook lifetime for a black hole that radiates only photons. Real holes also emit neutrinos, gravitons and, near 10^17 g, electrons and positrons. With those included (Page; the BlackHawk code), the standard scaling τ ≈ 10^66 (M/M☉)^3 yr gives about 10^17 yr, or roughly 3×10^24 s, for a 10^17 g hole. That is below 10^25 s. So the first clause holds only because the photon-only formula overestimates the lifetime about 30-fold. With realistic emission, part of the claimed window fails the result.
- **Known.** That PBHs in the asteroid-mass window outlive the universe and still evaporate eventually, with τ ∝ M³, is textbook material (Hawking 1974; Page 1976; Carr et al. reviews). It is also why the window's lower edge near 10^17 g is set by Hawking-radiation limits. Search: "primordial black hole Hawking evaporation lifetime 10^17 g asteroid mass dark matter". Sources: [arXiv:2010.04797](https://arxiv.org/abs/2010.04797), [BlackHawk arXiv:2012.12902](https://arxiv.org/pdf/2012.12902), [arXiv:2103.02815](https://ar5iv.labs.arxiv.org/html/2103.02815), [PRL 126, 171101 (2021)](https://ui.adsabs.harvard.edu/abs/2021PhRvL.126q1101C/abstract), [arXiv:1908.05403](https://arxiv.org/pdf/1908.05403).
- **Verdict: not worth keeping.** It restates a known result, and its numbers depend on an emission model that is wrong for this mass range.
