# Every populated dark species is ordinary-neutral, has a visible-sector mass, and there are no more of them than visible species

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [081-every-populated-dark-species-is-ordinary-neutral-has-a-visib-try2.lean](081-every-populated-dark-species-is-ordinary-neutral-has-a-visib-try2.lean)

## Result

Take any world where the mirror-matter hypothesis holds. Call a non-ordinary species **populated** if its abundance is strictly positive. Then:

1. There are at most as many populated dark species as there are ordinary species.
2. Every populated dark species has exactly the mass of some ordinary particle.
3. Every populated dark species has zero charge under every ordinary force.

This holds for every populated dark species, including any that the hypothesis never names as a twin. The hypothesis allows extra non-ordinary species that are not twins, and it says nothing directly about them. They are still forced to be empty. So the whole dark matter density sits in species whose masses copy the visible spectrum and that carry no ordinary charge. In particular, there can be no populated dark matter component with a mass absent from the visible sector, such as a generic WIMP. There can also be no populated millicharged component.

## How it follows from the hypothesis

1. Let S be the set of non-ordinary species and T the image of the ordinary species under the twin map σ. Each twin is non-ordinary, so T ⊆ S.
2. σ is injective on the ordinary species. So the sum of abundances over T equals the sum over ordinary p of abundance(σ p). By hypothesis that sum is the dark matter density.
3. By definition, the dark matter density is also the sum of abundances over all of S. Splitting S into T and S \ T shows that the total abundance on S \ T is zero.
4. Every abundance is nonnegative, so each species in S \ T has abundance zero. Therefore any populated dark species q lies in T, which means q = σ p for some ordinary p (`populated_is_twin`).
5. So the populated dark species form a subset of T, and T has at most as many elements as the ordinary set. This gives claim 1.
6. For a populated q = σ p, the mass clause gives mass q = mass p. The blindness clause gives charge q f = 0 for every ordinary force f. These are claims 2 and 3.

## Why the hypothesis is needed

Consider a world with species {0, 1}, where 0 is ordinary, and one ordinary force. Species 1 has abundance 1 (so the dark matter density is 1) and mass 2, while the only ordinary particle has mass 1. This is a valid World. Its single populated dark species has a mass that matches no ordinary particle, so the Result fails (`needs`).

```lean
/-- A dark species is populated if it is non-ordinary with positive abundance. In a
mirror-matter world: there are no more populated dark species than visible species, and
each populated dark species has the mass of some visible particle and no ordinary charge. -/
def Result (w : World) : Prop :=
  ((w.species \ w.ordinary).filter (fun q => 0 < w.abundance q)).card ≤ w.ordinary.card ∧
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧ ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping.**

**Match:** The three numbered claims are exactly what Result says: the count bound, a visible-sector mass for each populated dark species, and zero charge under every ordinary force. The commentary goes a little further than Result. "No generic WIMP" and "no millicharged component" are readings of the zero-charge and mass-copy clauses, not separate statements. "Zero ordinary charge" also conflicts with real mirror-matter models: in Foot's model, photon–mirror-photon kinetic mixing gives mirror particles a small effective ordinary charge (they are millicharged in practice). So the "no millicharged component" remark comes from the model, not from the physics. I still count this as a match.

**From the wild part:** No. This is just bookkeeping on the hypothesis as written.
- The hypothesis already says the twins' total abundance equals the whole dark matter density.
- The model says dark matter density is the sum over all non-ordinary species, and every abundance is at least zero.
- So the non-twin dark species must have zero abundance. That is a nonnegative-sum fact, not physics.
- The count bound is just "the image of an injective map is no larger than its domain."
- Equal mass and zero ordinary charge are copied directly from the mass and blindness clauses.

The result only repeats "mirror matter is all the dark matter" plus the definition of a twin. The mirror-universe idea does no work. The `needs` counterexample only shows the hypothesis is not vacuous. It does not show that the result says anything substantive. The PSI neutron-oscillation constraint, the one physically testable part, is not modelled at all.

**Novelty:** Known, since this is the textbook definition of mirror dark matter. Foot's reviews state it directly: each mirror particle has the same mass as its ordinary partner, the mirror sector is an exact copy, and it couples to ordinary matter only through the Higgs portal and kinetic mixing. Search: "mirror matter dark matter same mass spectrum as ordinary particles, no ordinary charges, Foot review."

Sources:
- [Foot 2014, arXiv:1401.3965](https://arxiv.org/abs/1401.3965v1)
- [Foot 2004, astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623)
- [Foot 2002, hep-ph/0207175](https://arxiv.org/pdf/hep-ph/0207175)
- [arXiv:0706.2694](https://www.arxiv.org/pdf/0706.2694)
- [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter)
