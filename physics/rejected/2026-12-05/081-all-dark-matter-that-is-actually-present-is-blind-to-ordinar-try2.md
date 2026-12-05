# All dark matter that is actually present is blind to ordinary forces and copies the mass and couplings of a visible particle

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [081-all-dark-matter-that-is-actually-present-is-blind-to-ordinar-try2.lean](081-all-dark-matter-that-is-actually-present-is-blind-to-ordinar-try2.lean)

## Result
Take any non-ordinary (dark) species whose cosmological abundance is strictly positive. Then:
1. it has zero coupling to every ordinary gauge force, so it is fully dark;
2. some visible species has exactly the same mass;
3. for every ordinary force f, some non-ordinary force g couples to it exactly as f couples to that visible species.

So every dark species that is actually populated is invisible to our forces. Its mass is in the visible mass spectrum, and it has a self-interaction sector that copies a visible one. The theory may contain other exotic dark species with arbitrary charges, including ordinary ones. The result says none of them can carry any of the dark matter density.

## How it follows from the hypothesis
1. Let D be the set of non-ordinary species and T the image of the ordinary species under the twin map σ. Because every twin is non-ordinary, T ⊆ D.
2. σ is injective on the ordinary species, so the sum of abundances over T equals the sum over ordinary p of abundance(σ p). By the dark-matter clause of the hypothesis, this equals dmDensity.
3. By definition, dmDensity is the sum of abundances over D. Splitting D into (D \ T) and T shows that the total abundance on D \ T is zero.
4. Abundances are nonnegative, so a dark species p with positive abundance and p outside T would make that total at least abundance(p) > 0. That is a contradiction, so p = σ q for some ordinary q.
5. For this twin σ q, the hypothesis gives zero charge under every ordinary force, mass equal to the mass of q, and for each ordinary force f the mirror force τ f, which is non-ordinary and carries charge equal to charge(q, f).

## Why the hypothesis is needed
Without the claim that the mirror sector makes up all of the dark matter, a dark species can be abundant and still feel ordinary forces. Take species {0, 1}, with ordinary species {0} and one force 0, which is ordinary. Every coupling equals 1, and species 1 has abundance 1. All World axioms hold. But species 1 is dark, has positive abundance and couples to the ordinary force 0 with strength 1, so Result fails. The key step (3–4) uses the equation "mirror abundance = dark matter density" in an essential way. Injectivity of the twin map and the equal-mass condition alone would not exclude this world's abundant charged dark species.

```lean
def Result (w : World) : Prop :=
  ∀ p ∈ w.species \ w.ordinary, 0 < w.abundance p →
    (∀ f ∈ w.ordinaryForces, w.charge p f = 0) ∧
    ∃ q ∈ w.ordinary, w.mass p = w.mass q ∧
      ∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces, w.charge p g = w.charge q f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (No).** Points 1–3 of the English do match the formal Result. The summary claims more than that:
  - "Has a self-interaction sector that copies a visible one" and "copies the couplings": Result only says that for each ordinary f there is *some* non-ordinary g with charge(p,g) = charge(q,f). That g can be one and the same force for every f, since Result has no injectivity in f and no τ structure. It also says nothing about charges of q under other forces. It is a numerical match, one value at a time, not a copied sector.
  - "Fully dark": Result only gives zero coupling to forces in `ordinaryForces`. It says nothing about mixing, gravity or any other coupling.
  - Smaller point: if q has zero charge under every ordinary force, clause 3 is met by any non-ordinary g on which p has zero charge. That makes "copies couplings" weaker still.
- **FROM_WILD (No).** Result is the hypothesis restated. The hypothesis already says twins σp are non-ordinary, blind to ordinary forces, equal in mass to p, and carry charge(σp, τf) = charge(p,f). Its last clause says twins carry all of dmDensity. The only step left is plain bookkeeping: injectivity turns the twin sum into the sum over the image, and with nonnegative abundances the leftover dark species must sum to zero, so each has zero abundance. Result then recovers the twin properties, with the "∃ g" form weaker than the τ statement in the hypothesis. No physics content is used beyond the defining clauses. The "why needed" countermodel only shows the clause is used. It doesn't show anything non-trivial follows from it.
- **NOVELTY (Known).** "Mirror particles have the same mass as their ordinary partners, don't feel ordinary gauge forces, and make up the dark matter" is the textbook definition of mirror dark matter (Foot; Berezhiani). It appears in [Foot, astro-ph/0407623](https://arxiv.org/abs/astro-ph/0407623), [Foot review 1401.3965](https://arxiv.org/abs/1401.3965v1), [Foot, astro-ph/0309330](https://arxiv.org/abs/astro-ph/0309330), [hep-ph/0207175](https://arxiv.org/pdf/hep-ph/0207175) and [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter). Search used: "mirror matter dark matter mirror particles same mass no ordinary interactions Foot review".
- **Verdict:** Not worth keeping. It is a tautological unpacking of the hypothesis, and the English summary claims more than Result proves.
