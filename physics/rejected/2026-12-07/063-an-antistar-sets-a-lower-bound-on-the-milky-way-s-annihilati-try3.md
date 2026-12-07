# An antistar sets a lower bound on the Milky Way's annihilation gamma-ray output

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [063-an-antistar-sets-a-lower-bound-on-the-milky-way-s-annihilati-try3.lean](063-an-antistar-sets-a-lower-bound-on-the-milky-way-s-annihilati-try3.lean)

## Result
Each stellar source s in the model has a mass accretion rate Ṁ_s and an annihilation gamma-ray luminosity L_γ,s. L_MW is the sum of L_γ,s over all sources inside the Milky Way, and f is the fraction of annihilation energy that comes out as gamma rays.

The result: some source s inside the Milky Way satisfies

  2 f Ṁ_s c² ≤ L_MW.

So the galaxy's total annihilation gamma-ray output is at least 2f c² times the rate at which ordinary interstellar matter falls onto one of its stars. Read the other way, any measured upper limit L_obs ≥ L_MW also bounds that star's accretion rate: Ṁ_s ≤ L_obs / (2 f c²). The bound does not depend on how many stars the galaxy has, or on how the other sources contribute.

## How it follows from the hypothesis
1. **Every source's annihilation luminosity is non-negative.** The `annihilation` law sets L_γ,s to either 0 or 2 f Ṁ_s c². In the second case f > 0, Ṁ_s ≥ 0 and c² ≥ 0, so the product is ≥ 0 (lemma `gammaLum_nonneg`).
2. **The hypothesis gives an antistar.** It supplies a source s inside the Milky Way with baryon number B_s < 0.
3. **The annihilation law fixes the antistar's luminosity.** Because B_s < 0, the law takes its first branch, so L_γ,s = 2 f Ṁ_s c². All ordinary matter that falls onto the antistar annihilates with an equal mass of antimatter.
4. **The total is at least this one term.** L_MW is a sum of non-negative terms (step 1), and s is one of those terms. So L_MW ≥ L_γ,s = 2 f Ṁ_s c².

## Why the hypothesis is needed
If there is no antistar, the annihilation law makes every L_γ,s equal to 0, so L_MW = 0. The result would then need some Milky Way star with Ṁ_s = 0. Take a galaxy with one ordinary star that accretes 1 kg/s, with f = 1. Its annihilation glow is 0, but 2 f Ṁ c² = 2c² > 0, so the result fails (`needs`). The bound holds only because matter meets antimatter in some star of the galaxy.

```lean
open Classical in
/-- Total annihilation gamma-ray luminosity of the Milky Way's sources (W). -/
def mwGammaLum (w : World) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => w.inMilkyWay s), w.gammaLum s

/-- Some Milky Way source accretes slowly enough that 2 f Ṁ c² is covered by the
galaxy's total annihilation gamma-ray luminosity. -/
def Result (w : World) : Prop :=
  ∃ s, w.inMilkyWay s ∧
    2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2 ≤ mwGammaLum w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The body of the claim says "some source s inside the Milky Way satisfies 2fṀ_s c² ≤ L_MW", which is what `Result` says. The headline goes further, though. "An antistar sets a lower bound" and "the bound holds only because matter meets antimatter" both suggest the source s is an antistar. `Result` doesn't say that. It is a bare existential over any source in the Milky Way. If any Milky Way star has zero accretion, `Result` holds with no antistar at all, because then 0 ≤ L_MW. The `needs` counterexample only rules out one hand-picked world where every star accretes. The claim also says L_obs bounds "that star's accretion rate", but `Result` never identifies which star. I was unsure whether this counts as a mismatch, so per the rule I answered NO.
- **FROM_WILD:** The whole physics content sits in the `annihilation` field of the structure, which is a modelling assumption: an antistar's luminosity is L_γ = 2fṀc². The proof uses the hypothesis only to pick that branch. After that it is "a sum of non-negative terms is at least any one of its terms", which is plain mathematics. The wild part (antimatter domains survived and antistars exist) adds nothing beyond selecting a source with B < 0. So the hypothesis is used trivially, and the result is a restatement of the assumption.
- **NOVELTY:** Gamma rays from interstellar matter accreting onto an antistar and annihilating at its surface is the standard picture behind the antistar searches. Dupourqué, Tibaldo & von Ballmoos (2021) use exactly this signal with Fermi-LAT data to set the limit f < 2.5×10⁻⁶ on the local fraction of antistars. The earlier Bondi-Hoyle estimates of antistar luminosity also use it. Reading an observed L_obs as an upper bound on Ṁ is how those papers' limits work.
- Not worth keeping.
- Search: "antistar accretion annihilation gamma-ray luminosity Fermi constraints Dupourque"
  - https://arxiv.org/abs/2103.10073
  - https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50
  - https://pos.sissa.it/395/613
  - https://arxiv.org/abs/astro-ph/0007180
  - https://arxiv.org/pdf/1401.7258
