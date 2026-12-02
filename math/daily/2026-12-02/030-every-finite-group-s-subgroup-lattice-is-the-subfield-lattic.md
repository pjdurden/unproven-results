# Every finite group's subgroup lattice is the subfield lattice of a number field

- Hypothesis: #30 Inverse Galois problem, positive answer ([file](../../hypotheses/030-inverse-galois-problem-positive-answer.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-02
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [030-every-finite-group-s-subgroup-lattice-is-the-subfield-lattic.lean](030-every-finite-group-s-subgroup-lattice-is-the-subfield-lattic.lean)

## Result
For every finite group G there is a number field K (a finite-dimensional field extension of ℚ) whose subfields are in order-reversing one-to-one correspondence with the subgroups of G. More precisely, the lattice of intermediate fields of K/ℚ is order-isomorphic to the dual of the subgroup lattice of G.

So any finite subgroup lattice, however irregular, would show up exactly as the arrangement of subfields inside some single number field.

## How it follows from the hypothesis
1. Fix a finite group G. The hypothesis gives a field K with an algebra structure over ℚ. K/ℚ is finite-dimensional and Galois, and there is a group isomorphism e : G ≃* Gal(K/ℚ).
2. Because K/ℚ is finite and Galois, the fundamental theorem of Galois theory (`IsGalois.intermediateFieldEquivSubgroup`) gives an order isomorphism from the intermediate fields of K/ℚ to the dual of the subgroup lattice of Gal(K/ℚ). It sends a subfield to the subgroup fixing it.
3. The isomorphism e⁻¹ : Gal(K/ℚ) ≃* G carries subgroups to subgroups and preserves inclusion. This gives an order isomorphism Subgroup Gal(K/ℚ) ≃o Subgroup G (`MulEquiv.mapSubgroup`). Its order dual is an isomorphism of the dual lattices.
4. Composing steps 2 and 3 gives IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ. K is finite-dimensional over ℚ, so K is the required number field.

## Why the hypothesis is needed
The Result only asks for some number field, not necessarily a Galois one. Even so, the subfield lattice of any finite extension of ℚ is an interval [H, Γ] in the subgroup lattice of the Galois group Γ of its Galois closure. To get exactly the subgroup lattice of G, you need a Galois group over ℚ, together with a subgroup H of it, so that the interval [H, Γ] looks like the subgroup lattice of G turned upside down. The easy choice is a Galois extension with group G, and producing one for arbitrary G is exactly the open inverse Galois problem.

No unconditional way of getting such intervals for all finite groups is known. Known constructions such as S_n over ℚ give intervals that end at S_n, not at G. The deep input in this proof is the hypothesis. The rest is the Galois correspondence and moving subgroups along an isomorphism.

```lean
/-- Every finite group's subgroup lattice, turned upside down, is the lattice of
subfields of some number field. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ Nonempty (IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:
- **Match.** The English body says "order-reversing one-to-one correspondence" and "the dual of the subgroup lattice". That is exactly `IntermediateField ℚ K ≃o (Subgroup G)ᵒᵈ`. "Number field" means a finite-dimensional extension of ℚ, which is what `FiniteDimensional ℚ K` says. "Subfields" covers ℚ and K themselves, as Mathlib's `IntermediateField` does. One flaw in wording: the heading, "subgroup lattice is the subfield lattice", drops the order reversal. The body states it correctly, so this does not change the verdict.
- **From the wild part.** Result is weaker than the hypothesis: it only asks for some number field, not a Galois one. Its subfield lattice would be an interval [H, Γ], turned upside down, inside some realizable Galois group Γ. The trap would be an unconditional construction, such as an interval in S_n or a group with the same subgroup lattice as G that is already realized. Neither is available in general:
  - If H contains a normal subgroup N with Γ/N ≅ G, the fixed field of N realizes G outright. So any unconditional construction needs H with essentially trivial core.
  - Showing a given finite lattice is an interval [H, Γ] in some finite group is the Pálfy–Pudlák problem. It is open even without the extra condition that Γ be realizable over ℚ.
  - For a sporadic simple group such as M23, I know of no other group with the same subgroup lattice, and none that is already realized. So Result for M23 is not known unconditionally.

  So Result does depend on the wild part.
- **Hostile caveat on worth.** The derivation is just the Galois correspondence plus moving subgroups along the isomorphism. Result is essentially the inverse Galois problem read at the level of lattices, and it is barely more than a restatement of the hypothesis. It would only matter if someone proved Result without the inverse Galois problem, and that would be an open lattice-representation problem of the Pálfy–Pudlák kind. As a consequence of the hypothesis it is thin. I'd keep it only as a low-value corollary.
- **Searches.**
  - "every finite lattice subfield lattice of a number field interval subgroup lattice Pálfy–Pudlák"
  - "lattice of intermediate fields number field isomorphic dual subgroup lattice of arbitrary finite group"

  Neither found this statement as a theorem or a conjecture. Related background:
  - [Finite lattice representation problem (Wikipedia)](https://en.wikipedia.org/wiki/Finite_lattice_representation_problem)
  - [DeMeo, Congruence lattices of finite algebras, arXiv:1204.4305](https://arxiv.org/pdf/1204.4305)
  - [Aschbacher, On intervals in subgroup lattices of finite groups, JAMS 2008](https://www.ams.org/jams/2008-21-03/S0894-0347-08-00602-4/)
  - [Pálfy, Intervals in subgroup lattices of finite groups](https://www.cambridge.org/core/books/groups-93-galwayst-andrews/intervals-in-subgroup-lattices-of-finite-groups/C260E93ED26537DB1F5E7DE13CC42C93)
  - [Interval enforceable properties of finite groups, arXiv:1205.1927](https://ar5iv.arxiv.org/html/1205.1927)
