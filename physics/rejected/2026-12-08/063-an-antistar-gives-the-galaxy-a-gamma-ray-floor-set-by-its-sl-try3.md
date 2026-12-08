# An antistar gives the galaxy a gamma-ray floor set by its slowest-accreting star

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [063-an-antistar-gives-the-galaxy-a-gamma-ray-floor-set-by-its-sl-try3.lean](063-an-antistar-gives-the-galaxy-a-gamma-ray-floor-set-by-its-sl-try3.lean)

## Result
Suppose a galaxy contains an antistar. Take any number `a` that is at most the accretion rate of every source. Then the galaxy's total annihilation gamma-ray luminosity, summed over all sources, is at least 2 f a c². So if every star in the galaxy takes in interstellar gas at a rate of at least `a`, the galaxy cannot be darker in annihilation gamma rays than 2 f a c². This holds no matter how many ordinary stars there are or where they sit. The bound depends only on a rate that applies to all stars, so it does not require knowing which source is the antistar.

## How it follows from the hypothesis
1. Every source has non-negative annihilation gamma luminosity. For an antistar it is 2 f Ṁ c², with f > 0 and Ṁ ≥ 0. For an ordinary star it is 0.
2. The hypothesis supplies a Milky Way source `s` with negative baryon number. Applying the annihilation law to it gives L_γ(s) = 2 f Ṁ(s) c².
3. Since all terms are non-negative (step 1), the total luminosity is at least the single term L_γ(s).
4. Since a ≤ Ṁ(s), f > 0 and c² ≥ 0, we get 2 f a c² ≤ 2 f Ṁ(s) c² = L_γ(s).
5. Combining steps 3 and 4 gives 2 f a c² ≤ total gamma-ray luminosity.

## Why the hypothesis is needed
Consider a galaxy with one ordinary star that accretes 1 kg/s. Every star accretes at least a = 1, but nothing annihilates, so the total gamma-ray luminosity is 0. That is below 2 f c² ≈ 1.8 × 10¹⁷ W, so the Result fails. The floor exists only because some source is made of antimatter. Which source it is, where it is, and how many ordinary stars are around it do not matter.

```lean
/-- Total annihilation gamma-ray luminosity of all sources (W). -/
def totalGamma (w : World) : ℝ := ∑ s, w.gammaLum s

/-- Gamma-ray floor: for any rate `a` that every source's accretion meets or exceeds,
the total annihilation gamma-ray luminosity is at least `2 f a c²`. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, (∀ s, a ≤ w.accretion s) →
    2 * w.gammaFrac * a * lightSpeed ^ 2 ≤ totalGamma w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text describes Hypothesis → Result correctly. "Suppose a galaxy contains an antistar" is the antecedent. The bound is 2·f·a·c² ≤ the sum of gammaLum over all sources, for any a at or below every source's accretion rate. The numbers in the counterexample are right: with f = 1, 2c² ≈ 1.8×10¹⁷ W. Two small points. The sum runs over all sources, including any outside galRadius. And "galaxy's total" really means the total over every modelled source. Neither adds anything beyond what Result says.
- **FROM_WILD.** The proof does not depend on the wild part.
  - The proof uses only one thing from the hypothesis: some source has baryonNumber < 0. That just selects the antistar branch of the `annihilation` axiom.
  - The η < 0 condition is never used, so the claim that antimatter domains survived plays no role. inMilkyWay is never used either.
  - The `inherit` axiom is also unused, so the "patchy baryogenesis" content does not appear.
  - All the physics is in a modelling assumption the authors put in by hand: L_γ = 2fṀc² on an antistar and 0 on an ordinary star.
  - The rest is standard math: a sum of non-negative terms is at least any one term, and a ≤ Ṁ(s) gives a monotone bound.
  - So the hypothesis is used only to pick which case of an assumed formula applies. That is trivial, instantiated use. The result amounts to restating "an antistar that accretes at rate Ṁ shines at 2fṀc²". It is also weaker than that: it bounds by the minimum accretion rate over every source, which is usually 0 or close to it in practice.
- **NOVELTY.** One search. Limits on antistars from the annihilation gamma rays of accreted gas are the standard method in the literature. Dupourqué et al. 2021 (Fermi 4FGL) and earlier work use Bondi–Hoyle accretion with L_γ ∝ Ṁc², giving L_γ ~ 3·10³⁵ (M/M☉)² v₆⁻³ erg/s. The Lean result is a cruder, distribution-free version of that idea. Nothing new.
- **Verdict:** do not keep. It is a tautological consequence of the assumed annihilation law and does not touch the antimatter-domain claim.

Sources:
- [Dupourqué et al. 2021, arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073) ([export mirror](https://export.arxiv.org/pdf/2103.10073))
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy, arXiv:1401.7258](https://arxiv.org/pdf/1401.7258)
- [X-ray signature of antistars in the Galaxy, arXiv:2109.12699](https://arxiv.org/pdf/2109.12699)
- [Antimatter in the Milky Way, arXiv:2112.15255](https://arxiv.org/pdf/2112.15255)
- [Anti-stars in the Milky Way and primordial black holes, arXiv:2205.14644](https://arxiv.org/pdf/2205.14644)
- [Where do the AMS-02 anti-helium events come from?, arXiv:1808.08961](https://arxiv.org/pdf/1808.08961)
- [Antimatter in the universe and Milky Way, arXiv:2608.10311](https://arxiv.org/pdf/2608.10311)
- [Tension between HST/JWST and ΛCDM, PBH, and Antimatter in the Galaxy, arXiv:2310.00671](https://arxiv.org/pdf/2310.00671)
