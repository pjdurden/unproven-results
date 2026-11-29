# Every populated dark species is a same-mass copy of a visible species, and their number is at most the visible count

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [081-every-populated-dark-species-is-a-same-mass-copy-of-a-visibl-try2.lean](081-every-populated-dark-species-is-a-same-mass-copy-of-a-visibl-try2.lean)

## Result

Take any world where the mirror hypothesis holds. Then every dark (non-ordinary) species that has any cosmological abundance at all satisfies two conditions:

1. its mass equals the mass of some ordinary species, and
2. it has zero coupling to every ordinary force.

Also, the number of dark species with positive abundance is at most the number of ordinary species.

So the dark matter that is actually present can contain no new mass scale, and no populated dark species can couple to visible forces. The populated dark sector can never have more members than the visible particle list, however large the full list of dark species is.

## How it follows from the hypothesis

1. Let D be the set of non-ordinary species and S = σ(ordinary) the set of mirror twins. The hypothesis maps every twin into D, so S ⊆ D.
2. σ is injective on the ordinary species. So the abundance summed over S equals the sum over ordinary p of abundance(σ p). The hypothesis sets that sum equal to the dark-matter density.
3. By the definition of a World, the dark-matter density is the abundance summed over all of D. Since S ⊆ D, that sum splits into the sum over D \ S plus the sum over S. Combined with step 2, the sum over D \ S is zero.
4. Every abundance is nonnegative, so a zero sum forces each term in D \ S to be zero. So any dark species q with positive abundance lies in S, which means q = σ p for some ordinary p (lemma `populated_in_image`).
5. For such q = σ p, the mass clause gives mass q = mass p. The blindness clause gives charge(σ p, f) = 0 for every ordinary force f.
6. Step 4 puts the set of populated dark species inside σ(ordinary). An image of a finite set is no larger than the set itself, so the count bound follows.

The key step is the abundance clause (mirror matter is all of the dark matter). The previous result never used it. Here it is what rules out any populated dark species outside the mirror sector.

## Why the hypothesis is needed

Without the hypothesis, a World can hold a dark species with positive abundance whose mass matches no ordinary species. The counterexample uses species {0, 1} with 0 ordinary, mass p = p, and all abundance on species 1. Species 1 is populated dark matter with mass 1, while the only ordinary mass is 0, so the first part of Result fails. Nothing in the definition of a World ties the dark sector's masses, couplings or size to the visible sector. Only the mirror hypothesis with its "all of the dark matter" clause does.

```lean
/-- The dark (non-ordinary) species that are actually populated in the cosmos. -/
def populatedDark (w : World) : Finset ℕ :=
  (w.species \ w.ordinary).filter (fun q => 0 < w.abundance q)

def Result (w : World) : Prop :=
  (∀ q ∈ w.species \ w.ordinary, 0 < w.abundance q →
      (∃ p ∈ w.ordinary, w.mass q = w.mass p) ∧
      (∀ f ∈ w.ordinaryForces, w.charge q f = 0)) ∧
  (populatedDark w).card ≤ w.ordinary.card
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal `Result` says that every populated non-ordinary species has the same mass as some ordinary species, has zero coupling to every ordinary force, and that the number of populated dark species is at most the number of ordinary species. The body text describes this accurately. The headline overclaims. It calls each populated dark species a "same-mass copy" of a visible one, but `Result` only gives an equal mass and zero visible couplings. It says nothing about the dark species having matching charges under mirror forces, and nothing about which ordinary species it pairs with. Many unrelated dark species can share the same mass witness, so "copy" claims structure that `Result` does not contain. "No new mass scale" is only a fair gloss if it means mass values. Since I'm unsure, the rule says NO.
- **FROM_WILD.** `Result` is just the hypothesis unpacked. The hypothesis states three things directly: twins have equal mass, twins have zero coupling to ordinary forces, and the twins' total abundance equals the whole dark-matter density. The only real step is the observation that if nonnegative terms over a subset add up to the full sum, every term outside the subset is zero. That puts every populated dark species inside σ(ordinary). The count bound is just that an image is no larger than its domain. The mass and coupling parts then copy the hypothesis clauses word for word. Nothing physically "mirror" is used. The matching mirror-force charges (`charge (σ p) (τ f) = charge p f`), the injectivity of τ, and the mirror forces themselves play no part. Any hypothesis of the form "dark matter consists entirely of species carrying properties X" would give "populated dark species carry X" in the same way. This is a restatement plus bookkeeping, not a consequence of the wild idea.
- **NOVELTY.** In the literature, unbroken mirror symmetry means exactly this: every mirror particle has the same mass as its ordinary partner, interacts with ordinary matter only through gravity (plus small kinetic mixing), and mirror matter is the dark matter. Foot's reviews say this explicitly. "Dark matter has no particle species beyond the mirror partners" follows immediately from the definition. Search: "mirror matter dark matter mirror particles same mass as ordinary particles exact parity symmetry Foot review" (one standard search; I did not check for reviews after 2014).
- **Verdict:** I would not keep this. It restates the definitions, and the headline wording overreaches.

Sources:
- [Foot, Mirror matter-type dark matter (astro-ph/0407623)](https://web3.arxiv.org/pdf/astro-ph/0407623)
- [Foot, Mirror dark matter: cosmology, galaxy structure and direct detection (1401.3965)](https://arxiv.org/abs/1401.3965v2)
- [Foot, Seven (and a half) reasons to believe in Mirror Matter (astro-ph/0102294)](https://arxiv.org/abs/astro-ph/0102294)
- [Wikipedia: Mirror matter](https://Www.Wikipedia.org/wiki/Mirror_matter)
