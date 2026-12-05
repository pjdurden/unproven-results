# A mirror world at least doubles the particle and force content, and its species are at least as heavy in total

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [081-a-mirror-world-at-least-doubles-the-particle-and-force-conte-try1.lean](081-a-mirror-world-at-least-doubles-the-particle-and-force-conte-try1.lean)

## Result
In any world where the mirror-matter hypothesis holds:
1. There are at least twice as many particle species as visible species.
2. There are at least twice as many gauge forces as visible gauge forces.
3. The masses of the non-ordinary (dark) species add up to at least the masses of the ordinary species.

So you cannot make the mirror picture work with a "small" dark sector, such as a single dark particle or a single extra force. However large the visible Standard Model is, the dark side must be at least as large, both in how many species it has and in their total mass.

## How it follows from the hypothesis
1. The twin map σ is injective on the ordinary species. That means the image of the ordinary set under σ has exactly as many elements as the ordinary set itself.
2. Every twin is non-ordinary, so that image lies inside `species \ ordinary`. This gives `card ordinary ≤ card (species \ ordinary)`.
3. Because `ordinary ⊆ species`, the species split into two disjoint parts: `card (species \ ordinary) + card ordinary = card species`. Combined with step 2, this gives `2 · card ordinary ≤ card species`.
4. The same argument applied to the injective force map τ, which sends visible forces to non-visible ones, gives `2 · card ordinaryForces ≤ card forces`.
5. Twins have the same mass as their partners, and σ is injective. So reindexing the sum turns the visible mass sum into the mass sum over the image of σ.
6. Masses are nonnegative and the image of σ is a subset of the dark species. So the mass sum over the image is at most the mass sum over all dark species.

## Why the hypothesis is needed
The structure on its own lets the dark sector be tiny. In the counterexample below there are two visible species, one dark species carrying all the dark matter, and one force. It has 3 species, while 2 · 2 = 4, so the first clause fails. Only the claim that every visible particle and force has its own distinct mirror twin forces the doubling and the mass bound.

```lean
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ∑ p ∈ w.ordinary, w.mass p ≤ ∑ p ∈ w.species \ w.ordinary, w.mass p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English points 1–3 match Result's three parts: twice as many species, twice as many forces, and dark mass sum at least the visible mass sum. The added line about not being able to use "a single dark particle or a single extra force" follows from the counting clauses and claims nothing new. The only wording issue is "its species are at least as heavy in total": Result bounds the mass of all non-ordinary species, not only the mirror twins. That is weaker than the wording suggests but not stronger, so it is acceptable.
- **FROM_WILD.** Result follows from how the hypothesis is encoded, not from the physics. Two parts of the hypothesis are enough: σ is injective on `ordinary` and sends it into `species \ ordinary`, and the same holds for τ. Basic finite-set counting then gives |ordinary| ≤ |species \ ordinary|, so 2·|ordinary| ≤ |species|, and the same for forces. The mass clause comes from the same injection plus equal twin masses and nonnegative masses.
  - The physical content plays no role. The claim that mirror matter *is* the dark matter (the abundance sum equal to `dmDensity`) is never used. Neither are the charge, blindness or mirror-force-coupling conditions.
  - "Every particle has a distinct twin of equal mass" already means "the dark sector is at least a copy of the visible sector". Result just restates the definition as an inequality.
  - Nothing here tests mirror stars, neutron–mirror-neutron oscillation, or anything else the literature treats as the content of the hypothesis.
- **NOVELTY.** "Mirror matter doubles the Standard Model particle content, with equal masses in the unbroken case" is the textbook definition. It goes back to Lee–Yang (1956) and to Kobzarev–Okun–Pomeranchuk.
  - Search run: "mirror matter doubles particle content of the Standard Model mirror twin same mass".
  - Wikipedia: Mirror matter ,  https://en.wikipedia.org/wiki/Mirror_matter
  - Foot's review, which says mirror particles "have the same masses as their corresponding ordinary matter counterparts" ,  https://arxiv.org/pdf/1401.3965v1
  - Berezhiani: parity restored by enlarging (doubling) the particle content ,  https://ar5iv.labs.arxiv.org/html/astro-ph/0407623
  - Experimental implications of mirror-matter dark matter ,  https://arxiv.org/pdf/astro-ph/0309330
- **Verdict: discard.** Result is a trivial counting consequence of the twin-map encoding, and the dark-matter part of the hypothesis is never used.
