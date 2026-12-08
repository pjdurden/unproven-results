# Mirror dark matter mirrors the visible mass spectrum and makes up at least half of all species

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [081-mirror-dark-matter-mirrors-the-visible-mass-spectrum-and-mak-try1.lean](081-mirror-dark-matter-mirrors-the-visible-mass-spectrum-and-mak-try1.lean)

## Result
In any world where the mirror-matter hypothesis holds, two things follow.

1. **Mass spectrum.** Every dark (non-ordinary) species with nonzero cosmological abundance has exactly the same mass as some ordinary particle. Dark matter can contain no particle with a mass that does not already appear in the visible sector.
2. **Counting.** The total number of species is at least twice the number of ordinary species. Equivalently, at least half of all particle species are dark.

## How it follows from the hypothesis
1. Let S be the image of the ordinary species under the twin map σ. Each twin is non-ordinary, so S is a subset of the dark set D = species \ ordinary.
2. σ is injective on the ordinary species. So the sum of abundance over S equals the sum of abundance(σ p) over the ordinary p, and the hypothesis says that sum equals the dark-matter density.
3. By definition, the dark-matter density is the sum of abundance over all of D. Split D into S and D \ S. The sum over D \ S must then be zero.
4. Abundances are nonnegative, so every species in D \ S has abundance exactly zero.
5. So a dark species with positive abundance must lie in S, which means it is σ p for some ordinary p. The twin-mass condition then gives it the mass of p.
6. Injectivity also gives |S| = |ordinary|, and S ⊆ D gives |ordinary| ≤ |D|. Since |D| + |ordinary| = |species|, it follows that 2·|ordinary| ≤ |species|.

## Why the hypothesis is needed
Take a world with the same layout as the hypothesis's own example (species {0, 1}, ordinary {0}), but give the dark species 1 mass 2 while the ordinary species 0 has mass 1. Species 1 carries all the dark matter, with abundance 1. That world satisfies every axiom of `World`, but its only abundant dark particle has a mass that does not appear in the visible sector, so part 1 of the Result fails. In general nothing in `World` ties the dark sector's masses to the visible ones. The constraint comes from the hypothesis requiring that the twins alone account for the whole dark density.

```lean
/-- Every abundant dark species has the mass of some visible species, and at least half of
all species are dark. -/
def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      ∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
  2 * w.ordinary.card ≤ w.species.card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: MATCH: The Lean `Result` and the body of the English claim say the same thing. Part (1): every dark species with positive abundance has the mass of some ordinary species. Because abundance is nonnegative, "nonzero" and "positive" mean the same here. Part (2): 2·|ordinary| ≤ |species|. The headline goes further than this. "Mirror dark matter mirrors the visible mass spectrum" suggests the two spectra are equal or in one-to-one correspondence. `Result` only gives one direction: the masses of abundant dark species are a subset of the visible masses. It says nothing about every visible mass appearing in the dark sector. The phrase "Dark matter can contain no particle with a mass..." is also loose, because `Result` does allow dark species whose mass has no visible match, as long as their abundance is zero. I am answering NO because of the headline.

FROM_WILD: The result is bookkeeping on the model's own definitions. It is not a physical consequence of mirror matter. Part (2) is a counting fact: an injective map from ordinary species into the non-ordinary species gives |ordinary| ≤ |species \ ordinary|. Part (1) follows from three hypothesis clauses: the twins' abundances add up to the whole of `dmDensity`, all abundances are nonnegative, and twins have the same mass as their partners. This is a finite-sum fact (if a sum of nonnegative terms equals the sum over a subset, every term outside the subset is zero) plus the equal-mass clause applied directly. The physics of the hypothesis (mirror forces, the charge conditions, the "passes through us" picture, neutron oscillations) is never used. The τ and charge clauses play no part in the result. So the result restates the stipulations "twins are all of the DM", "σ is injective" and "equal masses", which makes it a special case and a decorative use of the hypothesis.

NOVELTY: This is standard material. In exact mirror symmetry the particle content is doubled, mirror masses and couplings equal the ordinary ones (m_e′ = m_e, m_p′ = m_p), and the stable mirror particles make up the dark matter. Foot's reviews present this as a premise, not as a derived result. Search run: "mirror matter dark matter same mass spectrum as ordinary particles doubling of particle content".
- [Foot, astro-ph/0407623](https://web3.arxiv.org/pdf/astro-ph/0407623)
- [Foot, arXiv:1401.3965](https://arxiv.org/pdf/1401.3965v1)
- [Foot, astro-ph/0309330](https://ar5iv.arxiv.org/html/astro-ph/0309330)
- [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter)
- [Mirror Higgs parity, arXiv:1908.02756](https://arxiv.org/pdf/1908.02756) (a broken-symmetry variant in which mirror masses differ)

Verdict: not worth keeping.
