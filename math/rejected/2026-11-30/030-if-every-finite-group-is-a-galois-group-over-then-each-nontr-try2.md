# If every finite group is a Galois group over ℚ, then each nontrivial finite group is realized n times inside a single number field

- Hypothesis: #30 Inverse Galois problem, positive answer ([file](../../hypotheses/030-inverse-galois-problem-positive-answer.md), [Lean](../../formal/H030.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [030-if-every-finite-group-is-a-galois-group-over-then-each-nontr-try2.lean](030-if-every-finite-group-is-a-galois-group-over-then-each-nontr-try2.lean)

## Result
Fix a nontrivial finite group G and a natural number n. Then some number field K contains n pairwise distinct subfields L₁, …, Lₙ. Each Lᵢ is Galois over ℚ, and Gal(Lᵢ/ℚ) ≅ G for every i.

So once G is realized, it can be realized as many times as we like, and all of these realizations lie inside one number field.

## How it follows from the hypothesis
1. Apply the hypothesis to the finite group Gⁿ = (Fin n → G). This gives a finite Galois extension K/ℚ and an isomorphism e : Gⁿ ≃* Gal(K/ℚ).
2. For each i, let φᵢ : Gal(K/ℚ) → G be e⁻¹ followed by the i-th coordinate projection. φᵢ is surjective because φᵢ(e(mulSingle i g)) = g.
3. Let Lᵢ be the fixed field of ker φᵢ. A kernel is a normal subgroup, so Lᵢ/ℚ is Galois.
4. The Galois correspondence for normal subgroups gives Gal(Lᵢ/ℚ) ≅ Gal(K/ℚ)/ker φᵢ. The first isomorphism theorem gives Gal(K/ℚ)/ker φᵢ ≅ G.
5. Lᵢ has two ℚ-algebra structures: the one it inherits from K, and the one that every characteristic-zero field has. A ring has at most one ℚ-algebra structure, so the two are equal. This lets step 4 pass from one structure to the other.
6. Distinctness: suppose Lᵢ = Lⱼ with i ≠ j. Taking fixing subgroups of both sides gives ker φᵢ = ker φⱼ, because fixingSubgroup ∘ fixedField = id. Since G is nontrivial, pick g ≠ 1 in G. Then e(mulSingle j g) lies in ker φᵢ but not in ker φⱼ, which is a contradiction.

## Why the hypothesis is needed
Take n = 1. The Result then says that every nontrivial finite group G is the Galois group of some Galois extension of ℚ. The trivial group is realized by ℚ itself, so the n = 1 case is the full inverse Galois problem. The Result is therefore equivalent to the open hypothesis, and proving it outright would solve that problem.

The argument also uses the hypothesis at the larger group Gⁿ, not only at G. A single extension with group G does not by itself give n different ones inside a common field.

```lean
/-- Each nontrivial finite group `G` occurs, for every `n`, as the Galois group over `ℚ` of
`n` pairwise distinct Galois subfields of one number field `K`. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] (n : ℕ),
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K), FiniteDimensional ℚ K ∧
      ∃ L : Fin n → IntermediateField ℚ K, Function.Injective L ∧
        ∀ i, IsGalois ℚ (L i) ∧ Nonempty (G ≃* (L i ≃ₐ[ℚ] L i))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. A field that is a finite-dimensional ℚ-algebra is exactly a number field. The subfields Lᵢ are distinct because `L` is injective, and each Lᵢ is Galois over ℚ with Gal(Lᵢ/ℚ) ≅ G. The case n = 0 is vacuous in both versions, and the English adds no extra claim.
- **From the wild part.** The answer is NO because Result is a restatement of the hypothesis. The submission says so in its own "Why the hypothesis is needed" section. At n = 1, Result is the full inverse Galois problem: every nontrivial G is realized, and the trivial group is realized by ℚ. So Result ⇒ Hypothesis. Going the other way, Hypothesis ⇒ Result takes a short textbook step: realize Gⁿ, then take the fixed fields of the kernels of the n coordinate projections. Result is therefore logically equivalent to the open conjecture plus a routine Galois-correspondence step. It is a "restatement" in the sense the rubric excludes. The hypothesis is applied once at Gⁿ and everything after that is standard theory, so the proof adds no mathematical content beyond the conjecture.
- **Novelty.** The idea is folklore. If Gⁿ is realizable over ℚ, then G occurs as n distinct Galois subfields of one number field. Over Hilbertian fields, a group that is regular is realized by infinitely many pairwise linearly disjoint Galois extensions, which is stronger than Result. This is a standard remark: see [Root Clusters over Imperfect Hilbertian Fields](https://arxiv.org/pdf/2606.12660) and Serre's *Topics in Galois Theory*. Close variants also exist that assume IGP holds for G, for example [Inflated G-extensions for number fields](https://arxiv.org/html/2503.23946v1). One search ("inverse Galois problem every finite group realizable implies realized infinitely many times linearly disjoint G^n"). It found no paper stating this exact Lean theorem. Still, it is a routine corollary that anyone in the field would know, so I classify it as KNOWN.
- **Verdict:** not worth keeping. It is the conjecture restated as a corollary.

Sources:
- [Root Clusters and Multiclusters over Imperfect Hilbertian Fields](https://arxiv.org/pdf/2606.12660)
- [Inflated G-Extensions for Algebraic Number Fields](https://arxiv.org/html/2503.23946v1)
- [Root Clusters over Number fields](https://arxiv.org/pdf/2505.20238)
