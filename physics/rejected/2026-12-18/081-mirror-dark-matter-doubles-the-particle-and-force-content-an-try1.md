# Mirror dark matter doubles the particle and force content and includes an abundant species that is invisible to ordinary forces and shares an ordinary mass

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [081-mirror-dark-matter-doubles-the-particle-and-force-content-an-try1.lean](081-mirror-dark-matter-doubles-the-particle-and-force-content-an-try1.lean)

## Result
Take any world in which the mirror-matter hypothesis holds. Then:
1. There are at least twice as many particle species as ordinary species. Equivalently, at least half of all species are dark.
2. There are at least twice as many gauge forces as ordinary gauge forces.
3. There is a dark species with strictly positive cosmological abundance that has zero coupling to every ordinary force. Its mass equals the mass of some ordinary particle.

The hypothesis does not say directly that dark matter is invisible to our forces or that it is made of a particular species. Both facts come out only once you combine three things: the twin map is injective, the twins account for all of the dark matter, and the dark-matter density is positive.

## How it follows from the hypothesis
1. Unpack the hypothesis into the twin map σ, the mirror-force map τ and their properties.
2. σ is injective on the ordinary species and sends them into `species \ ordinary`. So `|ordinary| ≤ |species \ ordinary|`. Because ordinary ⊆ species, `|species \ ordinary| + |ordinary| = |species|`. Together these give `2|ordinary| ≤ |species|`.
3. The same argument with τ, `forces` and `ordinaryForces` gives `2|ordinaryForces| ≤ |forces|`.
4. Rewrite the observed positive dark-matter density as the sum of the twins' abundances, using the hypothesis's last clause. If every term of that sum were ≤ 0, the sum would be ≤ 0, which is a contradiction. So some ordinary `p` has a twin with `abundance (σ p) > 0`.
5. That twin `σ p` is non-ordinary. Its mass equals `mass p`, and the "twins are blind to ordinary forces" clause gives `charge (σ p) f = 0` for every ordinary force `f`.

## Why the hypothesis is needed
A generic `World` only requires some positive dark density. Take the world with species {0,1,2}, of which {0,1} are ordinary, and a single force {0}, which is ordinary. It is a valid `World` because species 2 carries all the dark matter. But it has 3 < 2·2 species and 1 < 2·1 forces, so the Result fails.

```lean
/-- Consequence of mirror dark matter: the dark sector at least matches the visible one in
number of species and forces, and some dark species with positive abundance is blind to
every ordinary force while having the mass of an ordinary particle. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∃ q ∈ w.species \ w.ordinary, 0 < w.abundance q ∧
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The numbered claims 1–3 say exactly what `Result` says: 2|ordinary| ≤ |species|, 2|ordinaryForces| ≤ |forces|, and there is a non-ordinary q with positive abundance, the mass of some ordinary p, and zero charge under every ordinary force. The title says the content "doubles", but the Result only gives "at least twice". This is a small overstatement and the body states it correctly. The counterexample in "Why the hypothesis is needed" is a valid `World` that breaks the Result.
- **From the wild part: no.** Every conjunct comes straight back out of a clause written into `Hypothesis`:
  - (1) and (2) are a counting fact: an injective map into `species \ ordinary` gives |ordinary| ≤ |species \ ordinary|. The doubling is just "every particle has a distinct twin", put into numbers.
  - (3) follows because a positive sum must have a positive term (`dm_pos` together with the last clause). The twin's mass and zero charges are copied directly from the mass clause and the "twins are blind to ordinary forces" clause.
  - None of the physics of mirror matter is used. There are no dynamics, no cosmology, no mirror stars and no neutron oscillation. The "wild" content is only repackaged definitions: injective maps, disjointness, and abundance summing to the DM density. The proof is a restatement plus two textbook facts about finite sets and sums, so it says nothing new about a mirror universe.
- **Novelty: known.** That mirror matter doubles the Standard Model particle and force content, that twins have equal masses, that they cannot feel ordinary gauge forces (apart from small portals such as kinetic mixing, which this model sets to zero), and that they make up the non-baryonic dark matter is the defining setup of the model. It is not a result. See Foot's reviews [astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623) and [1401.3965](https://arxiv.org/abs/1401.3965v2), [hep-ph/0207175](https://arxiv.org/pdf/hep-ph/0207175), [0706.2694](https://www.arxiv.org/pdf/0706.2694) and [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter).
- **Verdict:** Not worth keeping. The theorem is a tautology about how the model was encoded.
