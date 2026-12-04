# Every dark species with nonzero abundance is invisible to visible forces, has a visible-sector mass, and there are at most as many of them as visible species

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [081-every-dark-species-with-nonzero-abundance-is-invisible-to-vi-try3.lean](081-every-dark-species-with-nonzero-abundance-is-invisible-to-vi-try3.lean)

## Result
Take any world where mirror matter is the dark matter. Then:

1. **Dark matter is dark.** Every non-ordinary species with positive cosmological abundance has zero coupling to every ordinary gauge force.
2. **Its mass matches a visible particle.** Every such species has exactly the mass of some ordinary species, so no abundant dark matter species can sit at a mass that is missing from the visible spectrum.
3. **There are few of them.** The number of dark species with positive abundance is at most the number of ordinary species.

The hypothesis does not say that the dark sector contains only mirror twins. It allows extra non-ordinary species with any charges and masses, including species that couple to photons or have masses no visible particle has. The result shows that the clause "mirror abundance is all of the dark matter" removes all of these from the actual cosmological population.

## How it follows from the hypothesis
1. Let D = species \ ordinary and S = σ(ordinary). Each twin is non-ordinary, so S ⊆ D.
2. σ is injective on the ordinary species, so the sum of abundances over S equals ∑_{p ordinary} abundance(σ p).
3. Split the sum over D as (sum over D \ S) + (sum over S). The sum over D is the dark matter density by definition. By the hypothesis's abundance clause, the sum over S is also the dark matter density. So the sum over D \ S is 0.
4. Abundances are non-negative, so a single term is at most the sum. Any q in D \ S therefore has abundance ≤ 0. So every dark species with positive abundance lies in S, which means it equals σ p for some ordinary p (lemma `abundant_is_twin`).
5. For q = σ p, the charge clause gives charge(σ p, f) = 0 for every ordinary force f, and the mass clause gives mass(σ p) = mass p.
6. The positive-abundance dark species form a subset of S, and |S| ≤ |ordinary|. This gives the counting bound.

## Why the hypothesis is needed
Without it, nothing stops a non-ordinary species from carrying dark matter abundance while coupling to visible forces. `needs` builds such a world:
- species {0, 1}, with ordinary species {0}
- one force, 0, which is ordinary
- every charge equal to 1
- all of the dark matter density 1 carried by species 1

Species 1 is dark matter with positive abundance, but its charge under the visible force 0 is 1, so part 1 of the Result fails.

The key step is step 3. Injectivity, mass matching and charge copying alone would allow extra charged or oddly-massed dark species. The abundance clause, "mirror matter is the dark matter", is the only thing that forces those extra species to have zero abundance.

```lean
def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      (∀ f ∈ w.ordinaryForces, w.charge q f = 0) ∧
      ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
  ((w.species \ w.ordinary).filter (fun q => 0 < w.abundance q)).card ≤ w.ordinary.card
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`. Because `abundance_nonneg` holds, "nonzero abundance" means the same as `0 < abundance`. The three parts in the claim are the three conjuncts in `Result`: zero charge under every ordinary force, a mass equal to some ordinary species' mass, and the count bound. The prose does not claim anything beyond these.
- **FROM_WILD: NO.** The result only unpacks the definitions in `Hypothesis`:
  - The hypothesis already says twins have zero ordinary charge (`charge (σ p) f = 0`) and the same mass as their partners (`mass (σ p) = mass p`).
  - The abundance clause says all the dark matter sits in the twins. Since abundances can't be negative, every non-twin dark species must have zero abundance. That is the only argument, and it is basic bookkeeping about sums of non-negative numbers.
  - The count bound just says the image of a set under a map is no bigger than the set.
  - Put plainly: "if all dark matter is particles that are defined as invisible and mass-matched, then abundant dark matter is invisible and mass-matched." That restates the definition, and the physics in the hypothesis (mirror forces, copied charges, the separate mirror sector) does no work.
  - The model also leaves out the physics that matters. Foot's working mirror-dark-matter model needs photon–mirror-photon kinetic mixing with ε ~ 10⁻⁹. That mixing gives mirror particles tiny ordinary charges of ±εe, so part 1 ("exactly zero coupling") is false in the actual literature model. The hypothesis forbids it by assumption.
  - The exact-mass part also leaves out asymmetric mirror models (Berezhiani), where mirror masses differ from ordinary ones.
- **NOVELTY: KNOWN.** That mirror partners have the same masses as ordinary particles and do not interact with ordinary particles except through gravity and the mixing terms is the definition of the model, stated in the standard reviews.
  - Search: "mirror matter dark matter mirror particles same masses as ordinary particles no ordinary gauge interactions kinetic mixing."
  - Sources: [Foot review, arXiv:1401.3965](https://arxiv.org/abs/1401.3965v2); [Mirror matter-type dark matter, astro-ph/0407623](https://arxiv.org/pdf/astro-ph/0407623); [CMB implications of kinetic mixing, arXiv:1208.6022](https://arxiv.org/abs/1208.6022); [LUX constraint on kinetic mixing, arXiv:1908.03479](https://arxiv.org/pdf/1908.03479).
- **Verdict:** not worth keeping.
