# Every finite subgroup lattice, turned upside down, is the subfield lattice of a number field

- Hypothesis: #30 Inverse Galois problem, positive answer ([file](../../hypotheses/030-inverse-galois-problem-positive-answer.md), [Lean](../../formal/H030.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [030-every-finite-subgroup-lattice-turned-upside-down-is-the-subf-try1.lean](030-every-finite-subgroup-lattice-turned-upside-down-is-the-subf-try1.lean)

## Result
For every finite group `G` there is a number field `K` (a field that is finite-dimensional over ℚ) whose subfields, ordered by inclusion, form a lattice that is order-isomorphic to the subgroup lattice of `G` turned upside down. In other words, every finite lattice that arises as the subgroup lattice of a finite group appears, with its order reversed, as the complete list of fields between ℚ and some number field.

The statement says nothing about Galois groups or about `K/ℚ` being Galois. It only concerns how the subfields of a number field are arranged.

## How it follows from the hypothesis
1. Fix a finite group `G`. The hypothesis gives a field `K` with a ℚ-algebra structure, finite-dimensional and Galois over ℚ, and a group isomorphism `e : G ≃* (K ≃ₐ[ℚ] K)`.
2. `K/ℚ` is finite and Galois, so the fundamental theorem of Galois theory (`IsGalois.intermediateFieldEquivSubgroup`) gives an order isomorphism between `IntermediateField ℚ K` and the order dual of `Subgroup (K ≃ₐ[ℚ] K)`.
3. The inverse group isomorphism `e.symm` carries subgroups to subgroups and respects inclusion (`MulEquiv.mapSubgroup`). This gives an order isomorphism `Subgroup (K ≃ₐ[ℚ] K) ≃o Subgroup G`, and taking the order dual (`OrderIso.dual`) turns it into an isomorphism between the dual lattices.
4. Composing steps 2 and 3 gives `IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ`. Forgetting that `K` is Galois leaves exactly the Result.

## Why the hypothesis is needed
To prove the Result you need, for every finite group `G`, a number field whose subfield lattice is exactly the reversed subgroup lattice of `G`. The only general way to get such a lattice is to make `G` the Galois group of a Galois number field, which is the open inverse Galois problem itself. Some groups are already known to be Galois groups over ℚ (solvable groups by Shafarevich, and many simple groups through rigidity), but those results are not in Mathlib, and they leave many finite groups uncovered. For those groups, nothing known produces a number field with the required subfield lattice, whether Galois or not. Knowing which finite lattices occur as subfield lattices of number fields is itself an open problem. The hypothesis is what supplies the field, and Galois theory then moves the whole subgroup lattice of `G` into the subfields of that field.

```lean
/-- For every finite group `G` there is a number field `K` whose lattice of intermediate
fields `ℚ ⊆ L ⊆ K` is order-isomorphic to the subgroup lattice of `G`, reversed. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **MATCH.** The English matches the Lean `Result`. "Number field" is translated correctly as a field that is finite-dimensional over ℚ; characteristic 0 comes from `Algebra ℚ K`. The claim that "every finite lattice that arises as the subgroup lattice of a finite group appears, with its order reversed, as the complete list of fields between ℚ and some number field" is exactly `IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ` for every finite G. The English also says correctly that K is not claimed to be Galois. It adds no extra claim.
- **FROM_WILD.** The result does depend on the open problem: I know of no independent proof. The trick of embedding G in Sₙ fails, because the fixed field of G inside an Sₙ-extension has a subfield lattice that matches the subgroups of Sₙ containing G, not the subgroups of G. But the hypothesis is used in the most direct way possible. You instantiate it at G, apply the Galois correspondence once (`IsGalois.intermediateFieldEquivSubgroup`), carry the subgroups across the group isomorphism, and forget that K is Galois. So the Result is just the inverse Galois statement with Galois information removed. It is a special case that standard textbook Galois theory gives you immediately, and it says nothing about the conjecture itself. That is the "restatement or special case" exclusion, so the answer is NO.
  - It also adds no explanatory value. It would only be interesting if lattice-level realizability were known to be strictly easier than, or equivalent to, inverse Galois. Neither direction is shown here.
  - The "Why the hypothesis is needed" section overstates things in places. Its claim that nothing known produces such a field is asserted, not shown. One more point: for any H ≤ A with A realizable over ℚ, the fixed field of H has subfield lattice ≅ [H, A]ᵒᵈ. So the Result needs only an interval [H, A] ≅ Sub(G) with A realizable over ℚ, which is a weaker requirement than realizing G itself. The writeup does not look into this route.
- **NOVELTY.** I found no source that states this as a separate theorem. It is the routine Galois-correspondence corollary of the inverse Galois problem, and the related literature is about a different question: which lattices are intervals in subgroup lattices (Pálfy–Pudlák, Aschbacher). The obvious consequence is presumably folklore, but I can't cite a source that states it.
- **Verdict:** not worth keeping. It is a weakening of the hypothesis by one standard theorem.

Sources:
- [Inverse Galois problem (Wikipedia)](https://en.wikipedia.org/wiki/Inverse_Galois_problem)
- [Finite lattice representation problem (Wikipedia)](https://en.wikipedia.org/wiki/Finite_lattice_representation_problem)
- [Aschbacher, On intervals in subgroup lattices of finite groups (JAMS 2008)](https://www.ams.org/jams/2008-21-03/S0894-0347-08-00602-4/)
- [On representing some lattices as lattices of intermediate subfactors (arXiv math/0703248)](https://arxiv.org/pdf/math/0703248)
- [Galois Theory – a first course (arXiv 1804.04657)](https://arxiv.org/pdf/1804.04657)
