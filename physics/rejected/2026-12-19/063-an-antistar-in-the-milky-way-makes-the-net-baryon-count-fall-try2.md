# An antistar in the Milky Way makes the net baryon count fall at least two short of the baryon content, and breaks any fixed mass-per-baryon rule

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-makes-the-net-baryon-count-fall-try2.lean](063-an-antistar-in-the-milky-way-makes-the-net-baryon-count-fall-try2.lean)

## Result
Count only the sources inside the Milky Way. Then two things hold.

1. Add up the signed baryon numbers of these sources to get the net baryon number. Add up their absolute values to get the total baryon content. The net number is at least 2 smaller than the total content.
2. No single positive mass per baryon m gives every source's mass as M = m·B.

So in a galaxy with antistars, the net baryon number and the stellar masses no longer tell you how many baryons are present. The surveys' usual rule, mass equals baryon count times nucleon mass, fails for at least one star. The first statement is in fact equivalent to the hypothesis (see `reverse`).

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way that was born in a primordial domain with η < 0.
2. The model says baryon number is conserved (`inherit`). So s carries the sign of its birth domain: B_s < 0, which means B_s ≤ −1.
3. For every source t, |B_t| − B_t ≥ 0. Every term of the sum Σ_{Milky Way}(|B_t| − B_t) is therefore nonnegative, and the sum is at least the single term for s.
4. That term is |B_s| − B_s = −2B_s ≥ 2. The sum is a difference of two sums, so Σ B + 2 ≤ Σ |B|.
5. Suppose M_t = m·B_t for every Milky Way source, with m > 0. At s this would give M_s = m·B_s < 0. But every stellar mass is positive, so no such m exists.
6. (Converse.) Suppose the deficit of 2 holds. If no Milky Way source had B < 0, every |B_t| would equal B_t, and the deficit would be 0. So some Milky Way source has B < 0. Again by `inherit`, its birth domain has η < 0. That is the hypothesis.

## Why the hypothesis is needed
In `plainWorld` the only star is ordinary, with B = 1. The net count and the absolute count are then equal, so the deficit of 2 fails. More generally, the converse shows that the deficit happens exactly when a Milky Way star was born in an antimatter domain. Without that, the net baryon number always equals the baryon content.

```lean
open Classical in
/-- The sources lying inside the Milky Way. -/
def mwSrc (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => w.inMilkyWay s)

/-- The net baryon number of the Milky Way's sources is at least 2 below their total
baryon content, and no universal positive mass per baryon gives every source's mass. -/
def Result (w : World) : Prop :=
  (∑ s ∈ mwSrc w, w.baryonNumber s) + 2 ≤ ∑ s ∈ mwSrc w, |w.baryonNumber s| ∧
  ¬ ∃ m : ℝ, 0 < m ∧ ∀ s, w.inMilkyWay s → w.mass s = m * (w.baryonNumber s : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English describes Result accurately. Part 1 says the signed sum plus 2 is at most the absolute sum, counting only Milky Way sources. Part 2 says no positive m gives M = m·B for every Milky Way source. One line, "the surveys' usual rule … fails for at least one star", reads as physics commentary, but it says nothing beyond part 2.

**From wild: no.** Result does not depend on the wild part of the hypothesis.
- Only B_s < 0 for one Milky Way source is used. The antimatter-domain part (η < 0, "survived the Big Bang", patchy baryogenesis) plays no role in the proof.
- Part 1 is integer arithmetic. If an integer B ≤ −1, then |B| − B ≥ 2, and every other term |B_t| − B_t is nonnegative.
- Part 2 follows from the modelling assumption `mass_pos`. A positive mass cannot equal m times a negative B when m > 0.
- The write-up itself admits part 1 is equivalent to the hypothesis (`reverse`). So the result is a restatement of "some Milky Way source has negative baryon number", not a consequence of it.
- "Mass = m·B" with signed B is a straw rule. No survey uses signed baryon number for mass. Nucleon mass times |B| (baryon content) is unaffected.
- The physics in the hypothesis (annihilation luminosity L_γ = 2fṀc², accretion, gammaFrac) is never used. The checkable predictions are gamma-ray point sources and antihelium cosmic rays, and Result touches neither.
- The content amounts to "antimatter has negative baryon number but positive mass". That is a textbook fact, not a new result.

**Novelty.** I searched "antistars net baryon number mass-to-baryon ratio annihilation gamma-ray constraints Milky Way". The results covered only gamma-ray and microlensing limits on antistars. None states this inequality, because it is too trivial to publish. It is NOT FOUND in that sense only; the content is elementary.
- [Dupourqué et al. 2021, arXiv:2103.10073](https://arxiv.org/abs/2103.10073): 14 Fermi-LAT candidates, upper limit on the local antistar fraction
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50): about 2.5 antistars per million normal stars near the Sun
- [Bambi & Dolgov / von Ballmoos review, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [Anti-stars in the Milky Way and primordial black holes, arXiv:2205.14644](https://arxiv.org/pdf/2205.14644)

**Verdict:** don't keep it. Result is a trivial restatement of the hypothesis's antistar clause plus positive mass, and the wild antimatter-domain part is decorative.
