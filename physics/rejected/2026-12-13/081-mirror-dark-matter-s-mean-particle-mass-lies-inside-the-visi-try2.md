# Mirror dark matter's mean particle mass lies inside the visible mass range

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [081-mirror-dark-matter-s-mean-particle-mass-lies-inside-the-visi-try2.lean](081-mirror-dark-matter-s-mean-particle-mass-lies-inside-the-visi-try2.lean)

## Result
Weight each dark species' mass by its abundance and add these up over the dark sector. The total lies between two bounds. The lower bound is the lightest visible particle's mass times the dark-matter density. The upper bound is the heaviest visible particle's mass times the dark-matter density. So the abundance-weighted mean mass of a dark-matter particle falls inside the visible mass spectrum.

This is a prediction you could test. It rules out dark matter whose typical particle is lighter than every Standard-Model particle (ultralight axion-like dark matter). It also rules out dark matter whose typical particle is heavier than all of them (very heavy WIMPs or relics). Neither limit holds for dark matter in general.

## How it follows from the hypothesis
1. The twin map σ sends the visible species into the dark sector. So the set of twins T = σ(ordinary) is a subset of the dark species.
2. σ is injective, so summing over T is the same as summing over the visible species. The hypothesis then says the twins' total abundance is the whole dark-matter density.
3. Split the dark-sector sum of abundances into the part over T and the part outside T. The full sum is also the dark-matter density (`dm_def`), so the part outside T adds up to zero. All abundances are nonnegative, so every dark species that is not a twin has zero abundance.
4. Those species therefore add nothing to the abundance-weighted mass sum. The sum over the dark sector equals the sum over T. Reindexing through σ and using equal twin masses gives Σ over visible p of abundance(σp)·mass(p).
5. Pick a lightest visible particle a and a heaviest visible particle b. Each term abundance(σp)·mass(p) lies between abundance(σp)·mass(a) and abundance(σp)·mass(b), because abundances are nonnegative. Summing, and using step 2 again (Σ abundance(σp) equals the dark-matter density), gives the two bounds.

## Why the hypothesis is needed
Take a world with one visible species of mass 1 and one dark species of mass 2 that carries all the dark matter (density 1). This world satisfies every World axiom. Its abundance-weighted dark mass is 2, but the heaviest visible mass times the dark-matter density is 1. So the Result fails. Without mirror twins, nothing ties the dark sector's mass scale to the visible one.

```lean
/-- Abundance-weighted total mass of the dark (non-ordinary) sector. Divided by the
dark-matter density it is the mean mass of a dark-matter particle. -/
def darkMassMoment (w : World) : ℝ :=
  ∑ d ∈ w.species \ w.ordinary, w.abundance d * w.mass d

/-- The abundance-weighted mean dark-matter particle mass lies between the lightest and
the heaviest visible particle mass. -/
def Result (w : World) : Prop :=
  ∃ a ∈ w.ordinary, ∃ b ∈ w.ordinary,
    w.mass a * w.dmDensity ≤ darkMassMoment w ∧ darkMassMoment w ≤ w.mass b * w.dmDensity
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the Result agrees with the English. Because dmDensity > 0, "moment lies between mass·density bounds" is the same as "the mean dark mass lies in the visible range". It also does not matter that Result only says "some a, b" where the English says "lightest and heaviest", since the two are equivalent. The problem is that the English claims more than Result says. It calls this "a prediction you could test" that "rules out ultralight axion-like DM" and "very heavy WIMPs". Result is only a statement about the toy `World`. In the model, `mass` on ordinary species is arbitrary and nothing ties it to the real SM spectrum. The real visible range runs from neutrinos (about 0.01 eV or less) to the top quark (about 173 GeV), so the bound excludes almost nothing worth noting. The exclusion claims go beyond the theorem, so the answer is NO.
- **FROM_WILD.** The Result comes straight from a modelling choice, not from the wild physics. The Lean Hypothesis assumes that mirror twins have *exactly equal masses* and carry *all* of the DM abundance. Given that, the dark mean mass is a convex combination of visible masses, and "a weighted mean lies between the min and the max" is elementary maths. The interesting parts of the hypothesis (mirror forces, charges under τ, blindness to ordinary forces, injectivity of τ) play no role. The result only needs σ to be injective with equal masses, plus the abundance bookkeeping. It is a restatement of "mirror DM = copies of visible particles with the same masses". The equal-mass assumption is also not the general mirror hypothesis. In asymmetric or twin-Higgs mirror models (Berezhiani; twin Higgs), mirror masses are scaled by the ratio of the two sectors' electroweak VEVs, so the "prediction" fails for the very variants named in the hypothesis. The counterexample in "Why the hypothesis is needed" only shows that the equal-mass assumption is doing the work.
- **NOVELTY.** In the standard picture, each mirror particle has the same mass as its ordinary partner, which is the defining feature of exact mirror matter (Foot). Mirror DM is then mostly mirror H/He at about 1–4 GeV, e.g. mirror helium at 3.73 GeV, which is obviously inside the visible range. That a mixture of these has a mean mass in the visible range is implicit throughout the literature and adds nothing new.
- **Verdict:** not worth keeping. It is a trivial convex-combination consequence of a modelling assumption, and the English oversells it as a test.

Searched: "mirror dark matter particle masses same as ordinary mirror hydrogen helium mass GeV Foot".
- [Foot, arXiv:1003.0880 (mirror partners of the same mass)](https://www.arxiv.org/abs/1003.0880)
- [Foot, arXiv:1807.07221 (mirror helium ≈ 3.73 GeV)](https://arxiv.org/pdf/1807.07221)
- [Twin Higgs mirror matter, arXiv:2104.02074 (masses set by VEV ratio)](https://ar5iv.labs.arxiv.org/html/2104.02074)
- [JHEP11(2021)198](https://link.springer.com/doi/10.1007/JHEP11(2021)198)
