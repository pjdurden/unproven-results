# Mirror dark matter has zero coupling to every visible force, and each populated dark species copies a visible particle

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [081-mirror-dark-matter-has-zero-coupling-to-every-visible-force-try2.lean](081-mirror-dark-matter-has-zero-coupling-to-every-visible-force-try2.lean)

## Result
Take any world where the mirror hypothesis holds. Then two things are true.

1. **Dark matter is fully invisible to every visible force.** For every ordinary force f, the abundance-weighted total coupling of the dark sector to f is exactly zero: Σ_{q dark} abundance(q)·|charge(q,f)| = 0. The hypothesis does not say that the non-twin dark species are neutral. Some of them could couple to visible forces. Even so, the total still vanishes.
2. **Every dark species that actually carries density copies a visible particle.** Each such species has the mass of some visible particle p. For every visible force f, it feels none of f. Instead it feels a hidden force g, outside the visible set, with exactly p's coupling to f. The visible particle p cannot feel g.

So a detector built from ordinary matter and ordinary forces sees nothing at all in the dark matter. Yet the dark matter is not inert: it repeats visible physics in a hidden channel.

## How it follows from the hypothesis
1. Let D be the set of non-ordinary species and T = σ(ordinary) the set of twins. T ⊆ D, because every twin is non-ordinary.
2. σ is injective on the ordinary species. So the sum of abundances over T equals Σ_{p ordinary} abundance(σ p), and the hypothesis sets that equal to the dark matter density.
3. By `dm_def`, the dark matter density is also the sum over all of D. Splitting D into T and D \ T, the sum over D \ T must be 0.
4. Every abundance is nonnegative, so each species in D \ T has abundance 0. This is the key lemma `populated_is_twin`: a dark species with positive abundance is σ p for some ordinary p.
5. Take a visible force f and a term of the coupling sum. If the abundance is 0, the term is 0. Otherwise the species is a twin σ p, and the hypothesis says charge(σ p, f) = 0. So every term vanishes, and so does the sum.
6. For a populated dark species σ p: its mass equals mass(p), and for each visible force f, the hidden force g = τ f lies outside the visible forces. It satisfies charge(σ p, τ f) = charge(p, f), charge(p, τ f) = 0 and charge(σ p, f) = 0.

## Why the hypothesis is needed
Take a world with species {0, 1}, ordinary species {0}, forces = ordinary forces = {0}, every charge equal to 1, and abundance 1 on species 1 only. The dark matter density is 1, so this is a valid World. Its single dark species couples to the visible force, so the visible coupling density of dark matter is 1, not 0, and the first part of Result fails. Without the mirror structure, nothing stops the dark matter from carrying visible charge. The proof uses the clause saying twins are blind to ordinary forces, the clause putting all dark matter in the twins, and the mirror-charge clauses with τ.

```lean
/-- Mirror dark matter is invisible to all visible forces in aggregate, and each populated
dark species is an equal-mass copy of a visible particle: blind to every visible force,
it reproduces that particle's visible charges under hidden forces the particle cannot feel. -/
def Result (w : World) : Prop :=
  (∀ f ∈ w.ordinaryForces,
      ∑ q ∈ w.species \ w.ordinary, w.abundance q * |w.charge q f| = 0) ∧
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    ∃ p ∈ w.ordinary, w.mass q = w.mass p ∧
      ∀ f ∈ w.ordinaryForces, ∃ g ∈ w.forces \ w.ordinaryForces,
        w.charge q g = w.charge p f ∧ w.charge p g = 0 ∧ w.charge q f = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The detailed "Result" section of the English matches the Lean statement. Part 1 is stated as an abundance-weighted sum, and part 2 matches, including the hidden force g = τ f. But other parts of the English claim more than Result does:
  - The title says "zero coupling to every visible force." Result only says the abundance-weighted total coupling is zero. Dark species with zero abundance can still carry visible charge.
  - "A detector … sees nothing at all in the dark matter" is not in Result. Result covers only the `charge` entries. Gravity and mass do not appear in it.
  - The "Why the hypothesis is needed" world (forces = ordinary forces = {0}, every charge 1) is not the `notAlways` witness in Lean, which has charge 0 everywhere. There the hypothesis fails only because forces \ ordinaryForces is empty, so τ has nowhere to go. The English counterexample may be valid, but Lean has not checked it.
- **FROM_WILD:** Result just unpacks clauses the model puts in by hand.
  - Part 2 is the hypothesis clauses (equal mass; mirror charges under τ; twins blind to ordinary forces; ordinary particles blind to τ) moved from p to σ p, with g = τ f.
  - Part 1 combines "all DM is in the twins" with "twins have zero ordinary charge," using nonnegative-sum bookkeeping: dm_def plus injectivity of σ forces zero abundance outside the twin set.
  - No physics is derived. "Invisible dark matter" is assumed through the blindness clause `charge (σ p) f = 0`. The model also leaves out what makes mirror matter testable: photon–mirror-photon kinetic mixing ε, Higgs portal, and n–n′ mixing. Those couplings are exactly what the experiments cited in the hypothesis (PSI neutron oscillation) probe, and the clause sets them to zero.
  - The result is a restatement or special case of the definitions, so this is not worth keeping.
- **NOVELTY:** That mirror matter is an exact hidden copy of the Standard Model that interacts with ordinary matter only through gravity (plus small portals) is the textbook definition of the model. See Foot's reviews:
  - [arXiv:1401.3965](https://arxiv.org/abs/1401.3965v1) ([ADS](https://ui.adsabs.harvard.edu/abs/2014IJMPA..2930013F/abstract))
  - [astro-ph/0407623](https://ar5iv.labs.arxiv.org/html/astro-ph/0407623)
  - [hep-ph/0207175](https://ar5iv.labs.arxiv.org/html/hep-ph/0207175)
  - [arXiv:1211.1500](https://arxiv.org/pdf/1211.1500)
  - Search used: "mirror matter dark matter interacts with ordinary matter only via gravity and kinetic mixing review Foot".
