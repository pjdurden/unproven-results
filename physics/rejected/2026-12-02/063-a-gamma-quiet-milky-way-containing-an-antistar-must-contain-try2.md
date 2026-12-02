# A gamma-quiet Milky Way containing an antistar must contain a gas-starved star

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [063-a-gamma-quiet-milky-way-containing-an-antistar-must-contain-try2.lean](063-a-gamma-quiet-milky-way-containing-an-antistar-must-contain-try2.lean)

## Result
Pick any gamma-ray luminosity ceiling L, for example the faintest annihilation luminosity a survey could have detected. Suppose every source in the Milky Way shines at or below L in annihilation gamma rays. Then some source in the Milky Way accretes interstellar gas at a rate of at most

  Ṁ ≤ L / (2 f c²).

The case L = 0 is the striking one. If the Galaxy shows no annihilation gamma rays at all, some star in it accretes nothing: it sits in a perfect vacuum. The conversion factor is 2c² ≈ 1.8 × 10¹⁷ J/kg. Take f = 1 and an illustrative ceiling of L = 10²⁶ W. Then some Milky Way star accretes less than about 5.6 × 10⁸ kg/s, which is roughly 10⁻¹⁴ solar masses per year.

The result is about accretion. A gamma-ray upper limit alone, with no knowledge of which star is the antistar, bounds how much gas some star in the Galaxy can be taking in.

## How it follows from the hypothesis
1. The hypothesis gives a source s with ‖pos s‖ ≤ R_gal and baryon number below zero, born in a domain with η < 0.
2. Assume every Milky Way source has L_γ ≤ L. In particular L_γ(s) ≤ L.
3. Since B(s) < 0, the model's annihilation law takes its antimatter branch, so L_γ(s) = 2 f Ṁ(s) c².
4. f > 0 and c² > 0, so k = 2 f c² > 0.
5. The inequality 2 f Ṁ(s) c² ≤ L rearranges to Ṁ(s) · k ≤ L, which is Ṁ(s) ≤ L / k. The witness is s itself, and it lies in the Milky Way.

## Why the hypothesis is needed
Take a Galaxy with one ordinary star (B = +1, η = +1) accreting 1 kg/s. Its annihilation luminosity is exactly 0, so the ceiling L = 0 holds. But the only star accretes 1 kg/s > 0 = 0 / (2 f c²), so the Result fails. Without an antistar, gamma-ray darkness says nothing about accretion: matter stars can swallow any amount of gas without emitting annihilation light. The bound appears only because some star in the Galaxy turns infalling gas into gamma rays.

```lean
/-- Gamma-ray darkness forces gas starvation: if every Milky Way source has annihilation
luminosity at most `L`, then some Milky Way source accretes at most `L / (2 f c²)`. -/
def Result (w : World) : Prop :=
  ∀ L : ℝ, (∀ s, w.inMilkyWay s → w.gammaLum s ≤ L) →
    ∃ s : Fin w.nSrc, w.inMilkyWay s ∧
      w.accretion s ≤ L / (2 * w.gammaFrac * lightSpeed ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core English statement matches `Result`. Under any gamma-ray ceiling L, some Milky Way source has Ṁ ≤ L/(2fc²). The numbers check out: 2c² ≈ 1.8×10¹⁷ J/kg, and with f = 1 and L = 10²⁶ W the bound is about 5.6×10⁸ kg/s, or about 10⁻¹⁴ M☉/yr. But the English says more than the theorem. "It sits in a perfect vacuum" is a physical claim that Lean does not make. In the model, zero accretion only means the `accretion` field equals 0. The text also says a gamma-ray limit "bounds how much gas some star in the Galaxy can be taking in." That holds only inside this model, where annihilation happens only at the surface and emits a fixed fraction f. It ignores other emission channels and anything that hides the source. The rules say to answer NO when unsure, so NO.
- **FROM_WILD.** The result is a one-line rearrangement of a modelling assumption. The `annihilation` field says L_γ = 2 f Ṁ c² for B < 0, and `gammaFrac_mem` gives f > 0. The hypothesis is used only to supply a witness s with B(s) < 0, which picks the antimatter branch of that law. The η < 0 / "survived from the Big Bang" part, which is the wild content, is never used. `inherit` makes it redundant anyway. The "why needed" counterexample only shows that you need a witness on the right branch of the `if`. That makes it an instantiation of the modelling assumption, not a consequence of antistars existing.
- **NOVELTY.** The link between an antistar's accretion rate and its annihilation gamma-ray luminosity is the standard starting point of the antistar search literature. Dupourqué et al. turn Fermi-LAT luminosity limits into antistar limits through a Bondi accretion model, and reviews give L_γ ≈ 3×10³⁵ (M/M☉)² v₆⁻³ erg/s from Bondi accretion. Their use of the relation (ceiling plus accretion model, then an antistar constraint) is the same as this result's (ceiling plus antistar, then an accretion constraint). Nothing new here.
- **Search:** "antistar accretion annihilation gamma-ray luminosity Bondi accretion rate Dupourque Fermi constraint".
- **Verdict:** Don't keep it. It restates the model's own annihilation law.

Sources:
- [Dupourqué, Tibaldo & von Ballmoos 2021, arXiv:2103.10073](https://www.arxiv.org/abs/2103.10073v1)
- [Anti-stars in the Milky Way and primordial black holes, arXiv:2205.14644](https://arxiv.org/pdf/2205.14644)
- [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [X-ray signature of antistars in the Galaxy, arXiv:2109.12699](https://arxiv.org/pdf/2109.12699)
- [Antimatter and antistars in the universe and in the Galaxy, arXiv:1409.5736](https://arxiv.org/pdf/1409.5736)
