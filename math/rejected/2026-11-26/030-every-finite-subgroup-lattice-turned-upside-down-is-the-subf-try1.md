# Every finite subgroup lattice, turned upside down, is the subfield lattice of a Galois number field

- Hypothesis: #30 Inverse Galois problem, positive answer ([file](../../hypotheses/030-inverse-galois-problem-positive-answer.md), [Lean](../../formal/H030.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [030-every-finite-subgroup-lattice-turned-upside-down-is-the-subf-try1.lean](030-every-finite-subgroup-lattice-turned-upside-down-is-the-subf-try1.lean)

## Result
For every finite group G there is a finite Galois extension K/ℚ whose intermediate fields, ordered by inclusion, form a lattice that is order-isomorphic to the subgroups of G with inclusion reversed. Every subgroup lattice of a finite group would then occur exactly as the lattice of subfields of some Galois number field. In particular, K would have exactly as many subfields as G has subgroups. Normal subgroups would match subfields that are Galois over ℚ, and maximal subgroups would match minimal proper extensions of ℚ inside K.

## How it follows from the hypothesis
1. Fix a finite group G. The hypothesis gives a field K with a ℚ-algebra structure, with K finite-dimensional and Galois over ℚ, and a group isomorphism e : G ≃* Gal(K/ℚ).
2. The fundamental theorem of Galois theory (Mathlib's `IsGalois.intermediateFieldEquivSubgroup`) gives an order isomorphism from the intermediate fields of K/ℚ to the order dual of the subgroup lattice of Gal(K/ℚ).
3. Taking images of subgroups under the inverse isomorphism e⁻¹ gives an order isomorphism from the subgroups of Gal(K/ℚ) to the subgroups of G (`MulEquiv.mapSubgroup`).
4. Order isomorphisms pass to order duals (`OrderIso.dual`), so step 3 gives an order isomorphism from the dual subgroup lattice of Gal(K/ℚ) to the dual subgroup lattice of G.
5. Composing steps 2 and 4 gives the required order isomorphism from the intermediate fields of K/ℚ to the dual subgroup lattice of G.

## Why the hypothesis is needed
To prove the Result for a group G, you need a Galois number field whose subfield lattice matches the reversed subgroup lattice of G. Without the hypothesis, the only known way to get one is to realize G itself, or a group with the same subgroup lattice, as a Galois group over ℚ. For many finite groups this is an open problem. That includes several small simple groups, such as the Mathieu group M23, which has no known realization over ℚ. Nothing in Mathlib, and no unconditional argument, builds number fields with an arbitrary prescribed subfield lattice. In the derivation, the hypothesis supplies the field K in step 1, and Galois theory then moves the group's structure onto K's subfields.

```lean
/-- For every finite group `G` there is a finite Galois extension `K / ℚ` whose lattice of
intermediate fields is order-isomorphic to the subgroup lattice of `G` with the order reversed. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
        Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English claims more than the Result says. The Result only gives an abstract order isomorphism `IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ`. Nothing in it says normal subgroups correspond to subfields that are Galois over ℚ. Here is a counterexample. S₃ and C₃×C₃ have isomorphic subgroup lattices (both are M₄: a bottom, a top and 4 incomparable middle elements). So for G = S₃, the Result is already satisfied by a biquadratic-type C₃×C₃ extension, such as the compositum of two cyclic cubic fields. In that field every subfield is Galois over ℚ, yet S₃ has non-normal subgroups. The parts about "exactly as many subfields" and "maximal subgroups ↔ minimal extensions" are fine. The normality claim is unsupported.
- **FROM_WILD fails.** The Result is the hypothesis pushed through the fundamental theorem of Galois theory (`IsGalois.intermediateFieldEquivSubgroup`), a transport along `MulEquiv.mapSubgroup`, and `OrderIso.dual`. That is a strictly weaker restatement of the hypothesis, and the derivation is textbook bookkeeping. The Result keeps only the lattice and throws away the group structure. The hypothesis is used just to produce K, and everything after that is standard Galois theory, so this is a restatement or weakening rather than a real consequence. The "why the hypothesis is needed" section is also weak. The Result needs only some group with the same subgroup lattice as G, since lattice isomorphisms need not come from group isomorphisms, as S₃ vs C₃×C₃ shows. The writeup never seriously asks whether that is easier unconditionally. Either way, the content is no more than "IGP ⇒ IGP, viewed through the lattice."
- **NOVELTY.** Saying that intermediate fields form the subgroup lattice turned upside down is the standard Galois correspondence, found in any textbook. As a corollary of IGP it is immediate and gives nothing new. I found no source stating the lattice version as a separate result, and it is not worth stating as one.
- **Verdict:** discard.

Sources:
- [Galois correspondence handout (UCLA)](https://www.math.ucla.edu/~tsmits/Teaching/110C/Handouts/galcorr.pdf)
- [K. Conrad, Galois correspondence examples](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoiscorrexamples.pdf)
- [AATA, Fundamental Theorem of Galois Theory](https://judsonbooks.org/aata-files/aata-html/galois-section-fund-theorem-galois-theory.html)
- [Wikipedia: Inverse Galois problem](https://en.wikipedia.org/wiki/Inverse_Galois_problem)
