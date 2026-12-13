# Every abundant dark species copies a visible mass and ignores visible forces

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [081-every-abundant-dark-species-copies-a-visible-mass-and-ignore-try1.lean](081-every-abundant-dark-species-copies-a-visible-mass-and-ignore-try1.lean)

## Result
In any world where the mirror-matter hypothesis holds, take any non-ordinary (dark) species with strictly positive cosmological abundance. Two things are true of it:
1. Its mass equals the mass of some ordinary particle.
2. It has zero charge under every ordinary gauge force.

So the dark matter actually present in the universe is invisible to the visible forces, and its mass spectrum is a subset of the visible one. Any dark species that is not one of the twins must have zero abundance.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ, its injectivity on ordinary species, the fact that twins are non-ordinary, the equal-mass condition, the charge conditions, and the abundance-sum identity.
2. The image S = σ(ordinary) is a subset of species \ ordinary, because every twin is a non-ordinary species.
3. σ is injective, so the sum of abundances over S equals the sum over ordinary species of the abundance of σ p. By the hypothesis, that sum is the full dark matter density.
4. Let p be a dark species with positive abundance, and suppose p is not in S. Then the set S plus p still lies inside species \ ordinary. All abundances are nonnegative, so the sum over this larger set is at most the sum over all dark species, which is the dark matter density. That sum is abundance(p) + density, so abundance(p) + density ≤ density. This contradicts abundance(p) > 0. Therefore p = σ q for some ordinary q.
5. The hypothesis then gives mass(σ q) = mass(q), and charge(σ q, f) = 0 for every ordinary force f.

## Why the hypothesis is needed
Take a world with species {0, 1}, where 0 is the only ordinary species. Species 1 makes up all of the dark matter (abundance 1). Species 1 has mass 2 and species 0 has mass 1. All the World axioms hold. But the only abundant dark species has a mass that no visible particle has, so Result fails. Nothing in the World structure links the dark spectrum to the visible one. Only the claim that the dark matter is exactly the mirror twins does that.

```lean
/-- Every dark species that is actually present in the universe has the mass of some
visible particle and does not couple to any visible force. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.species \ w.ordinary, 0 < w.abundance p →
    ∃ q ∈ w.ordinary, w.mass p = w.mass q ∧ ∀ f ∈ w.ordinaryForces, w.charge p f = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline claim ("every abundant dark species copies a visible mass and ignores visible forces") says what `Result` says. The supporting text adds one more claim: "any dark species that is not one of the twins must have zero abundance". `Result` never states this, but it is the contrapositive used in step 4 and the hypothesis implies it. The "mass spectrum is a subset" wording is limited to abundant species, which is correct. So the English overreaches a little but stays faithful.
- **From the wild part: no.** `Result` just unpacks the definition of `Hypothesis`. The hypothesis says three things by fiat:
  - each twin σp has the same mass as p;
  - each twin has zero charge under every ordinary force;
  - the twins' total abundance equals the whole dark-matter density.

  The only real work is a sum argument with nonnegative terms and an injective σ: if the twins already make up the full total, every other dark species must have zero abundance. That is ordinary bookkeeping with nonnegative finite sums and has nothing to do with physics. What is left is a restatement of clauses (5), (6) and (7) of the hypothesis. Nothing about mirror parity is used: no parity symmetry, no mirror stars, no neutron oscillation n→n′, no dynamics. Any hypothesis saying "dark matter = some set of species with property P" proves "abundant dark species have property P" in the same way. The counterexample in the "why the hypothesis is needed" section only shows that the World axioms are weak. It does not show that the wild part does any work.
- **Physics problems.** The model's "zero ordinary charge" goes beyond the real theory. Foot's mirror dark matter relies on photon–mirror-photon kinetic mixing (ε ~ 10⁻⁹), which gives mirror particles a tiny ordinary electric charge. That mixing is the basis of every direct-detection claim he made (DAMA, CoGeNT, CRESST, CDMS). Berezhiani's asymmetric mirror models also give mirror particles masses different from their visible partners, because the mirror symmetry-breaking scale differs. So `Result` describes a cartoon that the cited literature itself departs from.
- **Novelty.** "Mirror particles have the same masses as ordinary ones and are dark to ordinary forces" is the textbook definition of the mirror sector (Foot's reviews astro-ph/0407623 and 1401.3965). It is not a new consequence.
- **Verdict.** Not worth keeping. It is a tautological unpacking of the definitions, with a modelling choice (exactly zero charge) that contradicts the main phenomenological version of the hypothesis.
- **Searches:** one standard search, "mirror matter dark matter same masses as ordinary particles kinetic mixing Foot review". Sources:
  - [arXiv:1401.3965 (Foot 2014 review)](https://arxiv.org/abs/1401.3965v2)
  - [astro-ph/0407623 (Mirror matter-type dark matter)](https://ar5iv.labs.arxiv.org/html/astro-ph/0407623)
  - [arXiv:1211.1500](https://arxiv.org/pdf/1211.1500)
  - [arXiv:1008.0685](https://arxiv.org/pdf/1008.0685)
