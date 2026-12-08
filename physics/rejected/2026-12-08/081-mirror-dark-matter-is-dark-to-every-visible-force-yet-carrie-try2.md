# Mirror dark matter is dark to every visible force yet carries a hidden copy of each visible coupling

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [081-mirror-dark-matter-is-dark-to-every-visible-force-yet-carrie-try2.lean](081-mirror-dark-matter-is-dark-to-every-visible-force-yet-carrie-try2.lean)

## Result
Assume mirror matter makes up all of the dark matter. Then two things hold:

1. **Dark matter cannot be seen through any visible force.** Take any non-ordinary species with nonzero abundance. Its coupling to every ordinary force is exactly zero. The hypothesis never says this about dark species in general. It only says it about twins. It is derived from the fact that the twins' total abundance accounts for all of the dark matter.
2. **Dark matter is not inert.** Take any ordinary particle `p` and any ordinary force `f`. There is a non-ordinary force `g` that no visible species couples to, and a dark species couples to `g` with exactly the strength that `p` couples to `f`. So every visible interaction strength reappears in the dark sector, carried by a force that ordinary matter cannot detect.

## How it follows from the hypothesis
1. Unpack the hypothesis into the twin map σ, the mirror-force map τ and the seven clauses.
2. Let `T` be the image σ(ordinary). The twins land in the dark sector, so `T ⊆ species \ ordinary`. Because σ is injective on ordinary species, `∑_{x∈T} abundance x = ∑_{p∈ordinary} abundance(σ p)` (`Finset.sum_image`).
3. That sum equals `dmDensity`, which by `dm_def` is the sum over all of `species \ ordinary`. Splitting that sum over `T` and its complement (`Finset.sum_sdiff`) shows the sum over the complement is zero.
4. Every abundance is nonnegative, so every species in the complement has abundance zero (`Finset.sum_eq_zero_iff_of_nonneg`). So a dark species with positive abundance must be a twin `σ p` (lemma `twin_of_abundant`).
5. Twins are blind to ordinary forces (charge clause, second part). So every abundant dark species has zero coupling to every ordinary force. This is part 1.
6. For part 2, take `g = τ f`. It lies in `forces \ ordinaryForces`. Every ordinary species has zero coupling to it (charge clause, third part). The twin `σ p` is dark and has `charge (σ p) (τ f) = charge p f` (charge clause, first part).

## Why the hypothesis is needed
Take a world with species {0, 1}, ordinary species {0}, and a single force 0 that is ordinary. Dark matter is present (species 1 has abundance 1). But there is no force outside the visible ones, so nothing in the dark sector can reproduce a visible coupling under a hidden force, and part 2 fails. A world with dark matter and no mirror forces is therefore a valid `World` in which `Result` is false.

```lean
/-- Dark matter is dark yet interacting: every abundant non-ordinary species has zero
coupling to every ordinary force, while for every ordinary particle and ordinary force
there is a non-ordinary force, felt by no ordinary species, under which some dark species
carries exactly the same coupling. -/
def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      ∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
  (∀ p ∈ w.ordinary, ∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces,
      (∀ r ∈ w.ordinary, w.charge r g = 0) ∧
      ∃ q ∈ w.species \ w.ordinary, w.charge q g = w.charge p f)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO): the headline and part 2 say more than Result.**
  - Result's part 2 only says some non-ordinary species q has `charge q g = charge p f`. It does not say q is abundant.
  - In the hypothesis, each twin's abundance can be zero. Only the total of the twins has to equal dmDensity. So the species carrying the "hidden copy" may not be part of the dark matter at all. The claims "Dark matter is not inert" and "mirror dark matter carries a hidden copy of each visible coupling" therefore go beyond what Result says.
  - The coupling can also be 0 (`charge p f = 0` is allowed). Then "not inert" is empty.
  - Part 1 matches correctly: "nonzero abundance" is the same as `0 < abundance` because abundances are nonnegative.
- **FROM_WILD (NO): Result just restates the hypothesis.**
  - Part 2 is one hypothesis clause read off directly, with g = τ f and q = σ p.
  - Part 1 takes two hypothesis clauses: twins are blind to ordinary forces, and twins make up all of the dark matter. It adds a sum-splitting argument that is pure bookkeeping (nonnegative terms adding to zero must each be zero).
  - So the result is built into the definition of the hypothesis. The counterexample only shows that the hypothesis contains the clause "mirror forces exist", which part 2 restates. Nothing depends on the physics of a mirror sector beyond what was written into the definition.
- **NOVELTY (KNOWN): this is the textbook definition of mirror dark matter.**
  - Mirror dark matter is defined as a G_SM⊗G_SM theory. Each mirror particle has the same mass as its ordinary twin, and the mirror sector has its own copies of the gauge forces. Mirror particles do not feel ordinary forces, apart from gravity and the small portals (photon–mirror-photon kinetic mixing ε ~ 1e-8 and the Higgs–mirror-Higgs coupling).
  - The formal model actually sets ε = 0. That leaves out kinetic mixing, which is the main way mirror dark matter could be detected.
  - Searched: "mirror matter dark matter mirror photon interactions same coupling constants Foot review". Sources: [arXiv:1401.3965](https://arxiv.org/abs/1401.3965v1), [astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623), [hep-ph/0207175](https://arxiv.org/pdf/hep-ph/0207175), [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter), [arXiv:0706.2694](https://www.arxiv.org/pdf/0706.2694).
- **Verdict:** Discard. It is a tautology dressed up as a result, and the English claim overstates it.
