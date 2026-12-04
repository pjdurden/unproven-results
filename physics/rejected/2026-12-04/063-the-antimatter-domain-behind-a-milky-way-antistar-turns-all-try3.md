# The antimatter domain behind a Milky Way antistar turns all of its accreted matter into gamma rays at efficiency 2f

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [063-the-antimatter-domain-behind-a-milky-way-antistar-turns-all-try3.lean](063-the-antimatter-domain-behind-a-milky-way-antistar-turns-all-try3.lean)

## Result
Suppose some star in the Milky Way is an antistar born in an antimatter domain. Then some primordial domain r has these two properties:
- r supplied the material of at least one Milky Way source.
- Take every star formed from r, inside or outside the Milky Way. Their combined annihilation gamma-ray luminosity equals 2 f c² times their combined accretion rate.

So that domain converts the ordinary matter falling onto its stars into gamma rays at a fixed efficiency of 2f per unit of accreted rest-mass energy. Its total gamma-ray output measures its total accretion directly. This holds for every star of the domain, including stars nobody has looked at and stars outside the Galaxy. No ordinary-matter domain can do this: its stars give zero annihilation luminosity whatever their accretion.

## How it follows from the hypothesis
1. The hypothesis gives a Milky Way source s with baryon number below 0 and η(origin s) < 0. Let r = origin s. Then r supplied a Milky Way source, namely s.
2. Take any star t born in r (origin t = r). Its birth domain has η < 0. Baryon number is conserved, so by `inherit` t also has negative baryon number. This step uses the sign of η for stars other than s. It is a statement about the whole domain, not about one star.
3. For each such t, the `annihilation` law then takes its antimatter branch: L_γ(t) = 2 f Ṁ(t) c².
4. Add this up over all stars of r, pulling the constant 2 f c² out of the sum (`Finset.mul_sum`, `Finset.sum_congr`). The domain's total gamma luminosity equals 2 f c² times its total accretion.

## Why the hypothesis is needed
Take a world with one ordinary star in the Milky Way, born in a matter domain, accreting at 1 kg/s. The only candidate domain is its own. That domain's annihilation luminosity is 0. The proposed identity would require 2 f c² × (at least 1 kg/s), which is positive. So Result fails. Without a surviving antimatter domain feeding the Galaxy, no Milky Way domain has to turn its accretion into gamma rays.

```lean
/-- Total annihilation gamma-ray luminosity (W) of all stars born in domain `r`. -/
def domainGamma (w : World) (r : Fin w.nReg) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.origin s = r), w.gammaLum s

/-- Total accretion rate (kg/s) of ordinary matter onto all stars born in domain `r`. -/
def domainAccretion (w : World) (r : Fin w.nReg) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.origin s = r), w.accretion s

/-- Some primordial domain that seeded the Milky Way is an exact annihilation calorimeter:
the summed gamma luminosity of all its stars equals 2 f c² times their summed accretion. -/
def Result (w : World) : Prop :=
  ∃ r : Fin w.nReg, (∃ s, w.inMilkyWay s ∧ w.origin s = r) ∧
    domainGamma w r = 2 * w.gammaFrac * lightSpeed ^ 2 * domainAccretion w r
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English adds a false claim.** It says "No ordinary-matter domain can do this: its stars give zero annihilation luminosity whatever their accretion." Result does not say this, and in the model it is wrong. If every star of a matter domain has accretion 0, both sides of the identity are 0, so the domain satisfies Result. The `World` structure allows `accretion = 0` (`accretion_nonneg`), and `plainWorld` is such a world, so `plainWorld` satisfies Result even though it has no antistar. Two more phrases go beyond Result: "measures its total accretion directly" and "turns all of its accreted matter into gamma rays." The "Why the hypothesis is needed" section only works because it chooses an accretion rate of 1 kg/s. It does not show that Result needs the hypothesis in general.
- **FROM_WILD fails because Result is the model's own assumptions summed over one domain.** The identity L_γ = 2f·Ṁ·c² is the `annihilation` axiom written into the structure. The step from "the domain has η < 0" to "every star in it is an antistar" is the `inherit` axiom. The hypothesis only supplies one domain with η < 0, which selects the antimatter branch of the `if`. That use is instantiation. It adds no physics about antistars surviving or patchy baryogenesis. Per star, the domain-wide statement is just the axiom again, and a linear sum over stars adds nothing. Result is also weaker than the hypothesis and does not distinguish it: worlds with no antistars, such as zero-accretion matter worlds, satisfy it too.
- **NOVELTY is KNOWN.** The physics is the standard picture: annihilation happens when ordinary interstellar matter accretes onto the antistar's surface, with Bondi–Hoyle accretion giving the gamma luminosity. Dupourqué, Tibaldo & von Ballmoos (2021) use this to model the 14 Fermi-LAT candidates and set the limit f < 1.6×10⁻⁴ at 95% confidence for a 10 solar-mass antistar. An earlier review (arXiv 1401.7258) uses a Bondi–Hoyle luminosity estimate for antistars. That a sum of linear per-star laws is linear is not a research result.
- **Verdict: not worth keeping.** Result rests on definitions, the English overstates it with one false claim, and the content is already in the literature.
- **Search:** "antistar accretion annihilation gamma-ray luminosity Bondi-Hoyle Dupourque 2021 Fermi antistar candidates".

Sources:
- https://arxiv.org/abs/2103.10073
- https://www.arxiv.org/pdf/2103.10073
- https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50
- https://physicsworld.com/?p=94541
- https://arxiv.org/pdf/1401.7258
- https://video.desy.de/media/downloadAttachment/key/fbd042d5bb0cf8f1b8c4d666edfdb788/maid/126
