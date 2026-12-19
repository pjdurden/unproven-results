# If mirror matter is all the dark matter, every populated dark species is a mass-twin of a visible particle and no visible force acts on it

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [081-if-mirror-matter-is-all-the-dark-matter-every-populated-dark-try2.lean](081-if-mirror-matter-is-all-the-dark-matter-every-populated-dark-try2.lean)

## Result
Take any World that satisfies the mirror hypothesis. Then every non-ordinary species with positive cosmological abundance has these two properties:
1. its mass equals the mass of some visible species;
2. its charge under every visible gauge force is zero.

This rules out every other kind of dark matter. A dark species can be populated only if it has a visible mass partner and no visible charge. So none of the following can make up any part of the dark density: a heavy WIMP heavier than every visible particle, a millicharged particle, or a light field whose mass matches no visible particle.

The rejected result only showed that some twin carries dark matter. This one rules out every dark species that is not a twin.

## How it follows from the hypothesis
1. Unpack the hypothesis to get the twin map σ and its properties: σ is injective on the ordinary species, sends them into the non-ordinary ones, preserves mass, and makes twins blind to the ordinary forces. The total twin abundance equals the dark-matter density.
2. Let S be the image of the ordinary species under σ. Then S is a subset of D = species \ ordinary.
3. σ is injective, so the sum of abundances over S equals the sum of the twin abundances. That equals the dark-matter density (`Finset.sum_image`).
4. By definition the dark-matter density is the sum of abundances over all of D. Split D into S and D \ S (`Finset.sum_sdiff`). The abundance summed over D \ S is then 0.
5. Every abundance is nonnegative, so a zero sum forces each term to be zero. Any species in D \ S therefore has zero abundance.
6. So a dark species q with positive abundance must lie in S, which means q = σ p for some ordinary p. Its mass equals the mass of p, and it has zero charge under every ordinary force.

## Why the hypothesis is needed
Here is a World with one visible species and one dark species. The dark species has positive abundance and carries charge 1 under the single visible force. All the World axioms hold, but the dark species feels a visible force, so Result fails. The hypothesis is what forces the dark density to sit entirely on the twins. Without it, nothing stops an extra dark component that couples to visible forces.

```lean
/-- Every dark-matter species that is actually populated has the mass of some visible
species and couples to no visible gauge force. -/
def Result (w : World) : Prop :=
  ∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
    (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
    ∀ f ∈ w.ordinaryForces, w.charge q f = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English claims more than Result.** Result only says that any populated dark species has the mass of some visible species and zero charge under every visible force. The English goes further. It says Result "rules out every dark species that is not a twin" and "rules out every other kind of dark matter." Result does not say that. A non-twin dark species with a mass equal to some visible mass and no visible charge passes Result as stated. The proof actually shows a stronger statement, that q = σ p for some ordinary p, but that is not what Result says. The three examples (a heavy WIMP, a millicharged particle, a light field with no mass partner) are correctly excluded. The overall framing is not.
- **FROM_WILD fails because Result is bookkeeping.** The hypothesis already states the key fact as an axiom: the twin abundances add up to dmDensity, which is the sum over all dark species. Every abundance is non-negative, so non-twin dark species must have zero abundance. That step is just `sum_image`, `sum_sdiff` and `sum_eq_zero_iff_of_nonneg`. The mass and charge properties are then the hypothesis's own twin clauses, read back out. In short, "mirror matter is all the dark matter" becomes "all populated dark matter has mirror properties." That restates the hypothesis. It contains no physics about mirror sectors. The counterexample showing the hypothesis is "needed" only shows that the axiom is not automatically true.
- **Physics problem: the model's zero-charge clause is wrong for the very model it cites.** Foot's mirror dark matter needs photon–mirror-photon kinetic mixing with ε ~ 10⁻⁹. That gives mirror particles small ordinary electric charges, so they are "millicharged" (nanocharged) under the visible photon. This is exactly the kind of particle the English claims is ruled out. Berezhiani's asymmetric mirror models also break exact mass equality between particles and twins. So "Result" holds only for an idealised version of the model that the cited literature itself departs from. Sources: [arXiv:0810.1317](https://arxiv.org/pdf/0810.1317) (cosmological bounds on mirror millicharges), [arXiv:1401.3965](https://arxiv.org/abs/1401.3965v2) (requires ε ~ 10⁻⁹), [arXiv:1208.6022](https://arxiv.org/abs/1208.6022), [astro-ph/0407623](https://ar5iv.arxiv.org/html/astro-ph/0407623), [arXiv:1211.1500](https://arxiv.org/pdf/1211.1500).
- **Novelty: the statement is known.** It is the standard definition of mirror dark matter: twins with the same mass that interact with us only through gravity (and, in the real model, through kinetic mixing). It is not a new consequence.
- **Searches run:** one, "mirror matter dark matter same mass as ordinary particles kinetic mixing Foot millicharged".
- **Verdict: discard.**
