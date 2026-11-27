# Every finite group has arbitrarily many Galois realizations over ℚ that meet pairwise only in ℚ

- Hypothesis: #30 Inverse Galois problem, positive answer ([file](../../hypotheses/030-inverse-galois-problem-positive-answer.md), [Lean](../../formal/H030.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [030-every-finite-group-has-arbitrarily-many-galois-realizations-try2.lean](030-every-finite-group-has-arbitrarily-many-galois-realizations-try2.lean)

## Result
Fix a finite group G and a natural number n. There is a number field K, Galois over ℚ, with subfields L₁, …, Lₙ such that:
- each Lᵢ is Galois over ℚ and Gal(Lᵢ/ℚ) ≅ G;
- Lᵢ ∩ Lⱼ = ℚ whenever i ≠ j.

When G is nontrivial, these fields are all different. So every nontrivial finite group would be the Galois group of n different number fields for every n, and any two of these fields would share nothing beyond ℚ.

## How it follows from the hypothesis
1. Apply the hypothesis to the finite group Gᶰ = (Fin n → G). This gives a finite Galois extension K/ℚ and an isomorphism e : Gᶰ ≃* Gal(K/ℚ).
2. For each i, the map πᵢ : Gal(K/ℚ) → G given by σ ↦ (e⁻¹σ)(i) is a surjective homomorphism (`proj`, `proj_surjective`). Its kernel Nᵢ is normal.
3. Let Lᵢ be the fixed field of Nᵢ. Since Nᵢ is normal, Lᵢ/ℚ is Galois with group Gal(K/ℚ)/Nᵢ. By the first isomorphism theorem this group is isomorphic to G (`of_fixedField_normal_subgroup`, `normalAutEquivQuotient`, `quotientKerEquivOfSurjective`). There is only one ℚ-algebra structure on a field, so these facts carry over to the structure used in the statement (`galois_transfer`).
4. Let i ≠ j. Then Nᵢ ⊔ Nⱼ is the whole group. To see this, write any g ∈ Gᶰ as g = (g · δᵢ(gᵢ)⁻¹) · δᵢ(gᵢ), where δᵢ(x) has x in coordinate i and 1 everywhere else. The first factor has coordinate i equal to 1. The second factor has coordinate j equal to 1 (`sup_ker_proj`).
5. The Galois correspondence is an order isomorphism from (subgroups)ᵒᵈ to intermediate fields. It therefore turns a join of subgroups into a meet of fixed fields, and it sends the whole group to ℚ. Hence Lᵢ ∩ Lⱼ = Fix(Nᵢ ⊔ Nⱼ) = ℚ (`fixedField_inf_eq_bot`).

## Why the hypothesis is needed
With n = 1, the Result already gives a Galois realization of G over ℚ. So the Result implies the full Inverse Galois Problem, and `reverse` proves this. The two statements are equivalent, so proving the Result outright would settle an open problem.

The forward direction does more than reuse a realization of G. It applies the hypothesis to the larger group Gᶰ. A group-theoretic splitting argument together with the Galois correspondence then turns that one realization into n realizations that meet pairwise only in ℚ.

```lean
/-- For every finite group `G` and every `n`, there is a finite Galois extension `K / ℚ`
containing `n` intermediate fields, each Galois over `ℚ` with Galois group isomorphic to `G`,
and any two of which intersect exactly in `ℚ`. -/
def Result : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
      ∃ L : Fin n → IntermediateField ℚ K,
        (∀ i, IsGalois ℚ (L i) ∧ Nonempty (G ≃* (L i ≃ₐ[ℚ] L i))) ∧
        ∀ i j, i ≠ j → L i ⊓ L j = ⊥
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English matches the Lean statement. It asks for a finite Galois extension K/ℚ with n intermediate fields Lᵢ. Each Lᵢ is Galois over ℚ with group isomorphic to G, and Lᵢ ⊓ Lⱼ = ⊥ for i ≠ j. The English adds that the fields are "all different when G is nontrivial". This is a correct, immediate consequence: if Lᵢ = Lⱼ then Lᵢ = ℚ, so G is trivial. It doesn't overclaim anything.
- **FROM_WILD:** NO. The Result is equivalent to the Hypothesis, as the write-up says itself: n = 1 gives back the Inverse Galois Problem, and `reverse` proves this. So it is a restatement with a cosmetic strengthening, not a new consequence. The upgrade comes from a standard trick: apply IGP to Gⁿ, take the kernels of the coordinate projections, and use the Galois correspondence. That is textbook group theory plus Galois theory. All the depth lies in invoking the hypothesis on Gⁿ instead of G, and nothing new is learned from the wild part. Any realization of Gⁿ already gives n linearly disjoint realizations of G, with or without IGP. This is folklore among people who work on the problem, so the Result says no more than IGP itself. As a hostile referee: not worth keeping.
- **NOVELTY:** One search ("inverse Galois problem realizable G^n implies infinitely many linearly disjoint realizations of G over Q") did not turn up this exact implication written down. It is still folklore-level, and nearby work studies the same thing: linearly disjoint realizations from parametric polynomials and Hilbert irreducibility (König–Rabayev–Sonn), and Gⁿ / pre-Galois reductions (Débès–Harbater).
- Sources:
  - [König–Rabayev–Sonn, arXiv 1701.01969](https://arxiv.org/abs/1701.01969v3)
  - [Débès–Harbater, Pre-Galois theory, arXiv 1906.06631](https://arxiv.org/pdf/1906.06631)
  - [Harbater, pre-Galois note](https://www.math.upenn.edu/~harbater/preGal.pdf)
  - [Wikipedia: Inverse Galois problem](https://en.wikipedia.org/wiki/Inverse_Galois_problem)
