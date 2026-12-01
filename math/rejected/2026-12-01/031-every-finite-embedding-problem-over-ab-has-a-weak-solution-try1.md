# Every finite embedding problem over ℚ^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [031-every-finite-embedding-problem-over-ab-has-a-weak-solution-try1.lean](031-every-finite-embedding-problem-over-ab-has-a-weak-solution-try1.lean)

## Result
Write G for the absolute Galois group of ℚ^ab. Take finite groups B and A, a surjective homomorphism α : B → A, and a continuous homomorphism φ : G → A. Then some continuous homomorphism ψ : G → B satisfies α ∘ ψ = φ.

In other words, G is a projective profinite group. Over ℚ^ab this means: whenever a finite Galois extension L/ℚ^ab has group A and B is any finite group extension of A, the field L sits inside a Galois extension M/ℚ^ab, and Gal(M/ℚ^ab) maps into B compatibly with α. This lifting property is not the same as "every finite group is a Galois group".

## How it follows from the hypothesis
1. Unfold the hypothesis. This gives a set X and a map ι : X → G with three properties: every open subgroup contains all but finitely many ι x, and continuous maps to finite groups exist and are unique for finitely supported data.
2. The kernel of φ is φ⁻¹{1}, so it is open. By step 1, φ(ι x) = 1 for all but finitely many x.
3. Define f : X → B. Set f x = 1 when φ(ι x) = 1. Otherwise set f x to a chosen α-preimage of φ(ι x), using that α is surjective. Then α(f x) = φ(ι x) for every x, and by step 2 f is 1 for all but finitely many x.
4. The existence part of freeness, applied to B and f, gives a continuous ψ : G → B with ψ(ι x) = f x.
5. α ∘ ψ is continuous: the preimage of each a in A is the union, over the finitely many b with α b = a, of the open sets ψ⁻¹{b}.
6. α ∘ ψ and φ are both continuous homomorphisms G → A. On each ι x they agree (by steps 3 and 4) with the finitely supported map x ↦ φ(ι x). The uniqueness part of freeness, applied to A, then gives α ∘ ψ = φ.

## Why the hypothesis is needed
Nothing in the definition of ℚ^ab, or in Mathlib's Galois theory, gives any lifting property for continuous homomorphisms out of Gal(ℚ̄/ℚ^ab). Proving the statement without the hypothesis would require the arithmetic fact that ℚ^ab has cohomological dimension at most 1, which comes from class field theory. Mathlib does not contain that. In the proof, freeness is what produces the lift ψ (step 4) and what forces α ∘ ψ = φ (step 6).

```lean
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly
solvable: continuous homomorphisms to a finite group lift along any surjection of
finite groups. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧
        α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

- **Match:** The English claim says G_{ℚ^ab} is projective, meaning every finite embedding problem has a weak solution. That is exactly what `Result` states, and the English adds nothing beyond it.
- **Not from the wild part:** `Result` is an unconditional theorem. ℚ^ab has cohomological dimension ≤ 1, so G_{ℚ^ab} is projective (Serre, *Galois Cohomology*, Ch. II, §3, Prop. 9, via class field theory). The write-up says this itself under "Why the hypothesis is needed". The hypothesis is used only because Mathlib lacks class field theory, not because the result depends on it. Also, every free profinite group is projective, and that is a textbook fact. The Lean proof is just the standard check that freeness gives lifting. So the proof uses only a weak, known consequence of freeness. It never uses what makes the conjecture hard: freeness of countably infinite rank, or every finite group occurring as a Galois group. The theorem is true and widely known, and this does not move toward Shafarevich's conjecture.
- **Novelty:** Harbater's notes say G_{ℚ^ab} is projective by [Serre, Ch. 2, Prop. 9]. They also define projective as "every finite embedding problem has a weak solution", the same wording as here. Projectivity is cited as the known step on the way to the open freeness conjecture.

Search: "absolute Galois group of Q^ab projective cohomological dimension 1"
- [Harbater, sc1.pdf](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Harbater, freegal.pdf](https://www2.math.upenn.edu/~harbater/freegal.pdf)
- [Encyclopedia of Mathematics: Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
- [Wikipedia: Cohomological dimension](https://www.wikipedia.org/wiki/Cohomological_dimension)
