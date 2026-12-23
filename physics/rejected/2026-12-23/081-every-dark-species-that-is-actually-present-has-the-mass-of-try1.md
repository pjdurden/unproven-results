# Every dark species that is actually present has the mass of some visible species

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [081-every-dark-species-that-is-actually-present-has-the-mass-of-try1.lean](081-every-dark-species-that-is-actually-present-has-the-mass-of-try1.lean)

## Result
Take any non-ordinary (dark) species that has positive cosmological abundance. Its mass equals the mass of at least one ordinary species. Put another way, the mass spectrum of the dark matter that exists contains only masses already found in the visible sector. A dark species whose mass matches no visible particle must have zero abundance.

## How it follows from the hypothesis
1. Unpack the Hypothesis to get the twin map σ. It is injective on the ordinary species, it sends them into the non-ordinary species, it keeps masses unchanged, and the twins' abundances sum to the dark matter density.
2. Suppose a dark species p has positive abundance, and suppose its mass differs from the mass of every ordinary species.
3. Then p is not in the image σ(ordinary). If p = σ q, then mass p = mass (σ q) = mass q, which contradicts step 2.
4. The image σ(ordinary) is a subset of species \ ordinary, by step 1.
5. Because σ is injective, the sum of abundances over σ(ordinary) equals the sum over ordinary of abundance ∘ σ, which is dmDensity.
6. Split the dark sum over species \ ordinary into its part on σ(ordinary) and the remainder. The full dark sum is dmDensity by `dm_def`, so the remainder sums to 0.
7. p lies in that remainder, and every abundance is non-negative. So abundance p is at most the remainder sum, which is 0. This contradicts abundance p > 0.

## Why the hypothesis is needed
Without the mirror hypothesis, the dark sector can hold any species of any mass. Here is a counterexample. The visible species is 0 with mass 1. The dark species is 1 with mass 2 and abundance 1, and it carries all the dark matter. Its mass matches no visible species, so the Result fails. It is the mirror claim (all the dark matter is carried by equal-mass twins) that ties the dark mass spectrum to the visible one.

```lean
def Result (w : World) : Prop :=
  ∀ p ∈ w.species \ w.ordinary, 0 < w.abundance p →
    ∃ q ∈ w.ordinary, w.mass p = w.mass q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim says that any non-ordinary species with positive abundance has the same mass as some ordinary species. That is exactly what Result says. The added sentence ("a dark species whose mass matches no visible particle must have zero abundance") is just the contrapositive, so it claims nothing extra.

**From the wild part.** No. Result is a bookkeeping restatement of two clauses written into the Hypothesis: twins have the same mass as their partners, and the twins' abundances add up to all of the dark matter. The proof only uses non-negative abundances and an injective reindexing of a sum, so the "remainder" of the dark sum must be zero. Every species with positive abundance is therefore a twin, and so it has an ordinary mass. That is "mirror matter is the dark matter, with equal masses" said again in other words. Nothing physical drives it:
- The mirror forces, the charge-sharing conditions and "the blindness conditions" (mirror particles ignore ordinary forces and vice versa) play no part. τ is never used.
- The dark-matter density is the sum over non-ordinary species only because `dm_def` defines it that way. That is a modelling choice.

The result also leans on exact mirror symmetry, which is the least wild version. In the asymmetric or broken-symmetry mirror models (Berezhiani), and in Twin Higgs, mirror masses are scaled by a ratio of the Higgs vacuum values in the two sectors, so Result fails there. One more modelling weakness: "species" lumps together elementary particles and bound states (mirror H, He, O, Fe), and the model says nothing about how those map onto each other.

**Novelty.** Known. Standard symmetric mirror dark matter is understood to be a mix of mirror nuclei whose masses equal the ordinary ones. Foot's direct-detection fits, for example, use mirror helium at m ≈ 3.73 GeV, an H′/He′ halo with some O′, and a component as heavy as Fe′. Equal masses are the defining feature of unbroken mirror symmetry; papers on broken-symmetry models point out that only there can the masses differ.
- Search run: Foot mirror dark matter, multi-component, mirror He/O/Fe with ordinary masses.
- URLs: https://arxiv.org/abs/1203.2387 ; https://arxiv.org/pdf/astro-ph/0405362 ; https://arxiv.org/pdf/hep-ph/0308254 ; https://www.arxiv.org/abs/1807.07221 ; https://physicsworld.com/a/dama-results-go-through-the-lo/ ; https://par.nsf.gov/servlets/purl/10359680 ; https://arxiv.org/abs/0706.2694

**Verdict.** Don't keep it. It's a tautological repackaging of the hypothesis and adds nothing to the physics.
