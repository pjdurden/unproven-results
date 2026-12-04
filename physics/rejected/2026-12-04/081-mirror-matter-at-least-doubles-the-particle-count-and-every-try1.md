# Mirror matter at least doubles the particle count, and every species carrying dark matter has an ordinary mass and no ordinary charges

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [081-mirror-matter-at-least-doubles-the-particle-count-and-every-try1.lean](081-mirror-matter-at-least-doubles-the-particle-count-and-every-try1.lean)

## Result
Suppose a world fits the mirror-matter hypothesis. Then:

1. **Species count:** the world has at least twice as many particle species as it has ordinary species.
2. **What dark matter can be made of:** take any non-ordinary species with positive cosmological abundance. Its mass equals the mass of some ordinary species, and it has zero charge under every ordinary force.

In words: dark matter can only sit in species whose masses copy the visible mass spectrum and which no visible force can see. A non-ordinary species that is not a mirror twin can exist in the world, but it must hold zero abundance.

## How it follows from the hypothesis
1. Let S be the image of the ordinary species under the twin map σ. Each twin is non-ordinary, so S lies inside the dark set D = species \ ordinary.
2. σ is injective on the ordinary species, so S has exactly as many elements as the ordinary set.
3. The ordinary species are a subset of all species. So |species| = |D| + |ordinary|. Since |D| ≥ |S| = |ordinary|, we get |species| ≥ 2 |ordinary|.
4. Because σ is injective, the sum of abundances over S equals the sum over ordinary p of abundance(σ p). The hypothesis sets this equal to the dark-matter density.
5. By the definition of dark matter, the density is also the sum over all of D. Split D into S and D \ S. The part over D \ S must then be 0.
6. Every abundance is non-negative, so each species in D \ S has abundance 0. A dark species with positive abundance must therefore lie in S, which means it is σ p for some ordinary p.
7. For such a twin σ p, the hypothesis gives mass(σ p) = mass(p) and charge(σ p, f) = 0 for every ordinary force f.

## Why the hypothesis is needed
Without the hypothesis, dark matter could sit in any species at all, including one that couples to visible forces. Take this world:
- species {0, 1}, with ordinary species {0}
- one force 0, which is ordinary
- every charge equal to 1
- species 1 has abundance 1

It satisfies every axiom of `World`. But its only dark species has positive abundance and charge 1 under the ordinary force, so `Result` fails. This is the theorem `needs`.

```lean
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Points 1 and 2 of the English match `Result`: 2·|ordinary| ≤ |species|, and any non-ordinary species with positive abundance has a mass equal to some ordinary species' mass and zero coupling to every ordinary force. The "In words" summary says more than that. It says "a non-ordinary species that is not a mirror twin … must hold zero abundance." `Result` never mentions σ or twins. It only says positive-abundance dark species have *some* ordinary mass and no ordinary charges. Membership in the twin image is an intermediate step of the proof, not part of the theorem. The theorem `needs` is cited but not shown. So the English claims more than `Result` states → NO.
- **FROM_WILD.** The result is bookkeeping that follows from how `Hypothesis` was written. (a) An injective map from `ordinary` into `species \ ordinary` gives |species| ≥ 2|ordinary| by simple counting. (b) If the dark-matter sum equals the sum over the image of σ and all terms are non-negative, every positive term must lie in that image. Equal mass and zero ordinary charge are then just read off the hypothesis's own clauses. Nothing physical about a mirror sector is used: no parity symmetry, no dynamics, no cosmology, no oscillations. Any hypothesis of the form "injective dark copies with property P make up all the dark matter" gives the same theorem. It restates the definition plus a counting lemma → NO.
- **Physics fidelity (hostile).** The formalization does not fit the cited literature well:
  - Foot's mirror dark matter needs photon–mirror-photon kinetic mixing with ε ~ 10⁻⁹. That gives mirror particles a tiny ordinary electric charge, and the direct-detection signals depend on it. `Hypothesis` forces `charge(σ p, f) = 0` exactly, which rules out the version the source actually studies.
  - Berezhiani's asymmetric mirror models break mirror parity so that v′ ≠ v, and then mirror masses differ from ordinary ones. The model's exact mass equality covers only the unbroken case.
  - The neutron–mirror-neutron oscillation highlighted in the status line, and the subject of the PSI search, needs a mixing term. The model forbids that term too.
- **NOVELTY.** The mirror sector doubling the particle content, mirror twins having the same masses as their partners when parity is unbroken, and mirror matter not feeling ordinary forces (apart from gravity and possibly kinetic mixing) are all part of the definition of the scenario in Foot's work. Sources: [Foot 2014 review, arXiv:1401.3965](https://arxiv.org/abs/1401.3965v2); [astro-ph/0407623](https://ar5iv.labs.arxiv.org/html/astro-ph/0407623); [arXiv:1211.1500](https://arxiv.org/pdf/1211.1500); [arXiv:1008.0685](https://arxiv.org/pdf/1008.0685); [arXiv:1111.6366](https://arxiv.org/pdf/1111.6366).
- **Verdict:** Not worth keeping. It restates the definitions with a counting step, and its zero-coupling assumption leaves out the kinetic mixing the cited physics relies on.
