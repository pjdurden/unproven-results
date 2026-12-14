# Mirror dark matter doubles the particle and force spectrum and limits how many species can carry dark matter

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [081-mirror-dark-matter-doubles-the-particle-and-force-spectrum-a-try1.lean](081-mirror-dark-matter-doubles-the-particle-and-force-spectrum-a-try1.lean)

## Result
Take any world where the mirror-matter hypothesis holds. Then three things are true:

1. There are at least twice as many particle species as visible species.
2. There are at least twice as many gauge forces as visible forces.
3. The number of non-ordinary species with positive cosmological abundance is no larger than the number of visible species.

Part 3 is the surprising one. Under the hypothesis, the dark sector can hold any number of extra species, but only as many of them as there are visible species can carry any dark matter at all. Every other dark candidate, such as an axion or a WIMP added on top of the mirror sector, must have exactly zero abundance.

## How it follows from the hypothesis
1. Lemma `double_card`: suppose `A ⊆ B` and an injective map sends `A` into `B \ A`. The image of `A` has the same size as `A` and does not overlap `A`. Both sets lie inside `B`, so `|A| + |A| ≤ |B|`.
2. Apply the lemma to the twin map σ on the species. This gives part 1.
3. Apply the lemma to the mirror-force map τ on the forces. This gives part 2.
4. The image σ(ordinary) lies inside the non-ordinary species. Because σ is injective, the total abundance over that image equals ∑_{p ordinary} abundance(σ p). By the hypothesis, this sum is the dark-matter density.
5. Split the dark-matter sum into two parts: the mirror image, and the rest of the non-ordinary species. By the definition of dark-matter density, the whole sum equals the density. From step 4 the mirror-image part also equals the density, so the rest sums to zero.
6. All abundances are nonnegative. A sum of nonnegative terms that equals zero has every term zero. So every dark species outside the mirror image has abundance 0.
7. Therefore every dark species with positive abundance lies in σ(ordinary). That set has exactly as many elements as the visible sector, which gives part 3.

## Why the hypothesis is needed
Consider the world with species {0, 1}, visible species {0} and a single force {0} that is visible. Nothing in the definition of a world rules this out. It has 1 force, which is less than 2 × 1 = 2, so part 2 fails. In general, a world only has to contain some positive dark matter. It does not require a doubled spectrum, and it does not limit how many dark species are populated. Those constraints come from the twin maps and from the claim that the mirror sector makes up all of the dark matter.

```lean
/-- Mirror-sector consequences: the particle spectrum and the force spectrum are at least
doubled, and at most as many non-ordinary species as there are ordinary species carry
any dark matter. -/
def Result (w : World) : Prop :=
  2 * w.ordinary.card ≤ w.species.card ∧
  2 * w.ordinaryForces.card ≤ w.forces.card ∧
  ((w.species \ w.ordinary).filter (fun p => 0 < w.abundance p)).card ≤ w.ordinary.card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Points 1–3 of the English do match `Result`. The commentary claims more. "Every other dark candidate, such as an axion or a WIMP added on top of the mirror sector, must have exactly zero abundance" is a per-species statement: every species outside σ(ordinary) has abundance 0. `Result` only says how many dark species have positive abundance (at most |ordinary|). It never says which ones, and it never mentions σ. That stronger fact appears in the proof (step 6) but was not exported to `Result`. Calling part 3 "the surprising one" also overstates it.
- **FROM_WILD:** None of the three parts depends on the physics of mirror matter.
  - Parts 1 and 2 are just counting: an injection from A into B \ A forces |B| ≥ 2|A|. The hypothesis encodes "a twin for every particle and force" as exactly such an injection, so the doubling is the definition restated. The mass equality and the charge and blindness conditions (equal masses, mirrored couplings, twins blind to ordinary forces) are never used.
  - Part 3 follows from two things. The hypothesis states that the mirror abundance sum equals `dmDensity`, and `dm_def` defines `dmDensity` as the sum over all non-ordinary species. With nonnegative abundances, everything else must be zero. That is "mirror matter is *all* of the dark matter" restated as bookkeeping. The physical content of "mirror world" plays no role.
  - The non-triviality witness (`notAlways`) only shows that the World structure allows a world with one force. That is a modelling choice, not physics. The result is decorative.
- **NOVELTY:** That the mirror sector doubles the particle and gauge content (G×G′, an exact copy of the SM) is how the model is defined. Every review says so (e.g. Foot, arXiv:1401.3965; Berezhiani, astro-ph/0102294). "If mirror matter is all of the DM, no other component carries abundance" is a tautology. Some literature actually argues the opposite physically: mirror baryons alone may not be enough and an extra CDM component may be needed (arXiv:2001.11504). So the hypothesis is contested, but the theorem adds nothing to the debate.
- Search run: "mirror matter dark matter doubles particle content gauge group G×G' mirror particles constitute all dark matter" (standard mode).
- **Verdict:** Not worth keeping.

Sources:
- [Foot, Mirror dark matter review (arXiv:1401.3965)](https://ar5iv.arxiv.org/html/1401.3965)
- [Berezhiani et al., Seven (and a half) reasons to believe in Mirror Matter (astro-ph/0102294)](https://arxiv.org/pdf/astro-ph/0102294)
- [Constraining galactic structures of mirror dark matter (arXiv:2001.11504)](https://arxiv.org/pdf/2001.11504)
- [Anti-dark matter: a hidden face of mirror world (arXiv:1602.08599)](https://arxiv.org/pdf/1602.08599)
