# Mirror dark matter has at least as many species as the visible sector, but no more populated species than visible ones

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [081-mirror-dark-matter-has-at-least-as-many-species-as-the-visib-try1.lean](081-mirror-dark-matter-has-at-least-as-many-species-as-the-visib-try1.lean)

## Result
Suppose every visible particle has a distinct mirror twin of equal mass, and the twins alone make up all of the dark matter. Let V be the number of visible species, D the number of non-visible species, and P the number of non-visible species with positive cosmological abundance. Then

P ≤ V ≤ D.

Two things follow. At least half of all particle species are dark. Yet no matter how large the dark sector is, at most as many dark species are actually populated in the universe as there are visible species. Any other exotic dark species, such as a sterile neutrino or an axion, must have exactly zero abundance.

## How it follows from the hypothesis
1. Take the twin map σ from the hypothesis. Let S be the image of the visible species under σ. Each twin is non-visible, so S is contained in the dark set.
2. σ is injective on the visible species, so |S| = V. Since S sits inside the dark set, V ≤ D. This is the second inequality.
3. Because σ is injective, the sum of abundances over S equals the sum of abundance(σ p) over the visible p. By hypothesis this sum is the dark matter density.
4. Split the dark set into S and its complement. The dark matter density is, by definition, the sum of abundances over the whole dark set. Comparing this with step 3 shows that the abundances over the complement sum to zero.
5. All abundances are nonnegative, so every dark species outside S has zero abundance.
6. So every dark species with positive abundance lies in S. That gives P ≤ |S| = V. This is the first inequality.

## Why the hypothesis is needed
Consider a world with visible species {0, 1}, one extra species {2}, and unit abundances. It satisfies every axiom of `World`, including positive dark matter density. But there are 2 visible species and only 1 dark species, so V ≤ D fails. The general axioms say nothing about how large or how populated the dark sector is. Only the twin map ties its size and its occupancy to the visible sector.

```lean
/-- The number of populated dark species is at most the number of visible species,
which in turn is at most the number of dark species. -/
def Result (w : World) : Prop :=
  ((w.species \ w.ordinary).filter (fun p => 0 < w.abundance p)).card ≤ w.ordinary.card ∧
  w.ordinary.card ≤ (w.species \ w.ordinary).card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** In Lean, `Result` is only P ≤ V ∧ V ≤ D. The "at least half of all species are dark" line is fine: since `ordinary ⊆ species`, the total is V + D, so V ≤ D gives D ≥ total/2. But the English also says "Any other exotic dark species, such as a sterile neutrino or an axion, must have exactly zero abundance." `Result` does not say that, and P ≤ V does not imply it. Counterexample: V = 1, D = 2, the one twin has zero abundance, and a non-twin dark species has positive abundance. Then P = 1 ≤ V, but a non-twin dark species is populated. The zero-abundance claim is an intermediate lemma (proof steps 4–5) that never reaches the formal statement. The English is stronger than `Result`, so it fails the "no more" test.

**2. FROM_WILD: NO.** The result does not depend on the physics. Only two pieces of `Hypothesis` are used:
- (a) σ is injective from the visible species into the dark set, which gives V ≤ D by counting.
- (b) The twins' abundances sum to `dmDensity`, combined with `dm_def` and `abundance_nonneg`. This forces every non-twin dark species to zero abundance, so P ≤ |σ(ordinary)| = V.

Both inequalities are elementary finite combinatorics: an injection bounds a cardinality, and a nonnegative sum that is already fully accounted for forces the rest to zero. The "wild" content is never used. Mass equality, the mirror forces τ, the charge mirroring, and the decoupling clauses (zero cross-charges) all go unused. You can delete them and the proof still works. The "mirror twins make up all the dark matter" clause is added by hand as a sum identity, and the theorem just reads it back as a support bound. This is a restatement of the modelling assumptions, not a consequence of mirror-sector physics. It also says nothing about mirror stars, neutron–mirror-neutron oscillation, kinetic mixing, or any observable.

**3. NOVELTY: KNOWN.** In the standard mirror-matter literature, the hidden sector is an exact copy of the Standard Model (G × G′). So the dark sector has exactly as many species as the visible one, which already gives V ≤ D, with equality. That stable mirror baryons and electrons (the mirror twins) make up the dark matter is the definition of the model, not a derived result. The generalized models by Foot (p ordinary, q mirror copies) count species the same way. The bound P ≤ V adds nothing beyond "only twins are dark matter," which is an assumption. I found no paper stating this as a theorem, but its content is trivial and already part of the model's definition.

Search: "mirror matter dark matter number of species same as ordinary particles exact copy Standard Model Foot Berezhiani".

Verdict: not worth keeping. The English overclaims, and the formal result is bookkeeping on the hypothesis's own definitions.

Sources:
- [Foot, Mirror dark matter review (arXiv:1401.3965)](https://arxiv.org/abs/1401.3965v2)
- [Foot, Mirror matter-type dark matter (astro-ph/0407623)](https://arxiv.org/pdf/astro-ph/0407623)
- [Foot, Generalized mirror matter models (hep-ph/0507294)](https://arxiv.org/pdf/hep-ph/0507294)
- [Berezhiani, Anti-dark matter: a hidden face of mirror world (arXiv:1602.08599)](https://arxiv.org/pdf/1602.08599)
