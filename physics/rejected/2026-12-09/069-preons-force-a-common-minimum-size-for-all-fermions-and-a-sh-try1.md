# Preons force a common minimum size for all fermions and a shared constituent

- Hypothesis: #69 Quarks and electrons are composite ([file](../../hypotheses/069-quarks-and-electrons-are-composite.md), [Lean](../../formal/H069.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [069-preons-force-a-common-minimum-size-for-all-fermions-and-a-sh-try1.lean](069-preons-force-a-common-minimum-size-for-all-fermions-and-a-sh-try1.lean)

## Result

If every quark and lepton is a bound state built from fewer basic species than there are quark and lepton species, then two things follow:

1. **Common compositeness scale.** There is one length r > 0 such that every quark and lepton, in all three generations, has a radius of at least r. In energy terms, there is a finite scale Λ ~ 1/r at which substructure shows up in all twelve fermions together.
2. **Shared constituent.** At least two different observed fermions contain the same basic species. This is the condition that lets constituent exchange produce a contact interaction between them.

Neither statement holds in the Standard Model picture, where every fermion is pointlike and each one is its own basic field.

## How it follows from the hypothesis

1. **No fermion is pointlike** (lemma `radius_pos`). The hypothesis gives each fermion f at least 2 constituents. If its radius were 0, `pointlike_iff` would force exactly 1 constituent, which is a contradiction. Since radius ≥ 0, the radius is strictly positive.
2. **The scale is uniform.** There are only 12 fermions, so `Finset.exists_min_image` gives one fermion f₀ with the smallest radius. Take r = radius f₀. Step 1 makes r > 0, and every other radius is at least r.
3. **Pick a constituent of each fermion** (lemma `shared`). Each content multiset is nonzero, so we can choose a species pick f inside the content of each f.
4. **Every pick is a used species.** pick f belongs to `constituentsUsed w`, so f ↦ pick f is a map from the 12 fermions into the set of used species.
5. **Pigeonhole.** The hypothesis says fewer than 12 species are used. So the map is not injective (`Fintype.exists_ne_map_eq_of_card_lt`): there are distinct fermions x ≠ y with pick x = pick y. That species lies in both x and y.

## Why the hypothesis is needed

In `elementaryWorld` every fermion has radius 0. A bound r > 0 with r ≤ radius f would give r ≤ 0, so Result fails there. Its second half fails too, because every fermion there is its own distinct basic field.

The model's other assumptions (nonempty content, additive charge, the pointlike condition) are therefore compatible with Result being false. What makes Result true is the wild part of the claim: every fermion has at least two constituents, and fewer basic species are used than there are fermions.

```lean
/-- A universal compositeness length bounds every fermion's size from below, and some
two distinct observed fermions share a basic constituent species. -/
def Result (w : World) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ f : Fermion, r ≤ w.radius f) ∧
  (∃ f g : Fermion, f ≠ g ∧ ∃ b, b ∈ w.content f ∧ b ∈ w.content g)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says more than `Result` does. `Result` only says two things: there is some r > 0 that is at most every radius, and two different fermions share at least one basic species. The English adds physics the formalisation doesn't contain:
  - It says "a finite scale Λ ~ 1/r at which substructure shows up in all twelve fermions together." Nothing in the model links radius to an energy scale or to where substructure would be observed. `radius` is an uninterpreted real number.
  - It says the shared species is "the condition that lets constituent exchange produce a contact interaction." The model has no dynamics, no exchange and no interactions.
  - It calls r a "common compositeness scale." In fact r is just the smallest of 12 positive numbers. The radii could differ by any amount, so nothing forces a common scale.
- **From the wild part.** The result does not really rest on the wild part. Each half is a simple consequence of the model's own definitions:
  - *First half.* `pointlike_iff` defines "radius 0" to mean "exactly one constituent." "At least 2 constituents" then gives radius > 0 by definition. After that, any finite set of positive reals has a positive minimum. The physics is all in the modelling axiom, which turns "composite" into "nonzero size" by definition. The hypothesis only enters through that relabelling.
  - *Second half.* This is pigeonhole straight from the conjunct "fewer than 12 species used." It is close to a restatement of that conjunct and does not even need the "≥ 2 constituents" part. It is also trivially true for many non-preon worlds. For example, a world where two fermions are the same single basic field gives a shared species with no compositeness at all.
  - The `elementaryWorld` counterexample only shows that the hypothesis isn't redundant. It doesn't show the result says anything substantive.
- **Novelty.** The physics behind this is standard. If quarks and leptons are composite at a scale Λ, binding forces produce flavour-diagonal four-fermion contact interactions with strength ~g²/Λ². This is Eichten, Lane and Peskin, "New Tests for Quark and Lepton Substructure," PRL 50, 811 (1983). It is the basis of the PDG compositeness review and of the LHC contact-interaction limits cited in the hypothesis. The mathematical content (minimum of a finite set, pigeonhole) is elementary.
- **Searches:** one, for "Eichten Lane Peskin 1983 new tests for quark and lepton substructure contact interactions compositeness scale."
  - [SLAC-PUB-3128](https://www.slac.stanford.edu/pubs/slacpubs/3000/slac-pub-3128.pdf)
  - [PRL 50, 811](https://link.aps.org/doi/10.1103/PhysRevLett.50.811)
  - [PDG 1998 compositeness review](https://ccwww.kek.jp/pdg/1998/s054.pdf)
  - [hep-ph/9609298](https://ar5iv.labs.arxiv.org/html/hep-ph/9609298)
- **Verdict:** Discard. The result is a definitional unpacking plus pigeonhole, and the English presents it as physics the model doesn't contain.
