# An accretion floor on antimatter-born stars forces a gamma-ray floor for the whole Milky Way

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [063-an-accretion-floor-on-antimatter-born-stars-forces-a-gamma-r-try2.lean](063-an-accretion-floor-on-antimatter-born-stars-forces-a-gamma-r-try2.lean)

## Result
Let f be the gamma-ray fraction and c the speed of light. Take any number Ṁ₀. Suppose every Milky Way source that formed in a primordial domain with negative asymmetry (η < 0) accretes interstellar matter at a rate of at least Ṁ₀. Then the total annihilation gamma-ray luminosity of the Milky Way, summed over every source inside the galactic radius, is at least 2 f Ṁ₀ c².

The premise is only about stars born in antimatter domains. It says nothing about which sources exist, where they are, or what they are made of. The conclusion is about one quantity that can be measured for the whole Galaxy. So if a gamma-ray survey bounds the Galaxy's total output by some L, then some Milky Way source from an antimatter domain must accrete less than L / (2 f c²).

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with baryon number below zero, born in a domain with η < 0.
2. s lies in the Galaxy and its birth domain has η < 0, so the premise applies to it: Ṁ₀ ≤ Ṁ(s).
3. s is made of antibaryons, so the annihilation law takes its active branch: L_γ(s) = 2 f Ṁ(s) c².
4. f > 0 and c² ≥ 0, so multiplying step 2 through gives 2 f Ṁ₀ c² ≤ L_γ(s).
5. Every source has L_γ ≥ 0. Ordinary stars give exactly 0, and antistars give 2 f Ṁ c² with f > 0 and Ṁ ≥ 0. So the sum over all Milky Way sources is at least its single term L_γ(s).
6. Chaining steps 4 and 5 gives 2 f Ṁ₀ c² ≤ the total Milky Way luminosity.

## Why the hypothesis is needed
Take a world with no antimatter-born star in the Galaxy, such as `plainWorld`, which has one ordinary star born in a domain with η = +1. There the premise holds vacuously for every Ṁ₀. The total gamma luminosity is 0, because an ordinary star has no annihilation. With Ṁ₀ = 1 kg/s the result would require 2 f c² ≤ 0, which is false. So the gamma-ray floor exists only because some Milky Way star comes from an antimatter domain.

```lean
/-- Total annihilation gamma-ray luminosity of all sources inside the Milky Way (W). -/
def World.galGammaLum (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius), w.gammaLum s

/-- If every Milky Way source born in an antimatter domain (η < 0) accretes at least Ṁ₀,
then the Galaxy's total annihilation gamma-ray luminosity is at least 2 f Ṁ₀ c². -/
def Result (w : World) : Prop :=
  ∀ M0 : ℝ,
    (∀ s, w.inMilkyWay s → w.eta (w.origin s) < 0 → M0 ≤ w.accretion s) →
    2 * w.gammaFrac * M0 * lightSpeed ^ 2 ≤ w.galGammaLum
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The main English statement matches `Result`. The sum covers sources with ‖pos‖ ≤ galRadius, and the premise covers Milky Way sources whose birth domain has η < 0. The problem is the corollary added after it: "if a survey bounds the total by L, then some antimatter-born Milky Way source must accrete *less than* L/(2fc²)." Take the contrapositive of `Result` with the bound galGammaLum ≤ L. You can only use Ṁ₀ > L/(2fc²), and because there are finitely many sources this gives accretion *≤* L/(2fc²), not strictly less. The "less than" version is false when one antistar's accretion is exactly L/(2fc²) and the total equals L. The corollary also needs the hypothesis without saying so. That is a small overstatement, but it is a claim the Lean does not prove, so under the strict rule the answer is NO.
- **FROM_WILD.** The result is the `annihilation` field of the structure applied to the one witness the hypothesis supplies. In that model, any antistar accreting Ṁ shines at 2fṀc², and every other term is ≥ 0. The wild content (patchy baryogenesis, antistars actually in the Galaxy) plays no role beyond producing an index s. The "why needed" section only shows that an empty sum is 0. It is also worth noting that, given `inherit`, the hypothesis's two conditions baryonNumber < 0 and η(origin) < 0 say the same thing, so the stated "survived domain" part adds nothing. The result follows from the modelling assumption, so FROM_WILD is NO.
- **NOVELTY.** Antimatter accreting ordinary matter and glowing in gamma rays at about Ṁc² is the standard way antistars are constrained. Dupourqué, Tibaldo & von Ballmoos (PRD 103, 083016, 2021) use exactly this accretion-annihilation picture with Fermi-LAT 4FGL-DR2: 14 candidates, f < 2.5×10⁻⁶ for a disk population, weaker limits for a halo population. A floor on summed luminosity that comes from a floor on accretion is a trivial bookkeeping version of that. Search used: "antistars Fermi LAT accretion annihilation gamma-ray luminosity constraint Dupourque 2021".
- **Verdict:** don't keep it. It is a decorative instantiation of the model's own annihilation law, and it is already well known.

Sources:
- [arXiv:2103.10073](https://arxiv.org/abs/2103.10073)
- [PRD 103, 083016](https://link.aps.org/doi/10.1103/PhysRevD.103.083016)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [PoS ICRC2021 613](https://pos.sissa.it/395/613)
