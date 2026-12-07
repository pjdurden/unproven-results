# Shafarevich's conjecture implies every finite embedding problem over ℚ^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try1.lean](031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try1.lean)

## Result

Take the absolute Galois group G of ℚ^ab with its Krull topology. Let α : B ↠ A be a surjective homomorphism of finite groups, and let φ : G → A be a continuous homomorphism, which means each fibre of φ is open. Then there is a continuous homomorphism ψ : G → B with α ∘ ψ = φ.

In Galois terms: suppose L/ℚ^ab is a finite Galois extension whose group is a quotient A of a finite group B. Then the map Gal(ℚ̄/ℚ^ab) → A lifts through B. This is the "weak" form of the embedding problem, because ψ need not be surjective. Equivalently, Gal(ℚ̄/ℚ^ab) is a projective profinite group. This is a different statement from "every finite group is a Galois group over ℚ^ab". That statement needs a surjection from G onto the group, and this one does not.

## How it follows from the hypothesis

1. Unpack freeness. We get a set X, a map ι : X → G with ι x in every open subgroup for all but finitely many x, and the universal property for finite targets with existence and uniqueness.
2. Since B is finite and α is onto, A is finite. The kernel of φ is the fibre over 1, so it is an open subgroup. By step 1, φ(ι x) = 1 for all but finitely many x.
3. Choose a section s : A → B of α with s(1) = 1. Set f(x) = s(φ(ι x)). Then f(x) = 1 for all but finitely many x.
4. The universal property for B gives a continuous homomorphism ψ : G → B with ψ(ι x) = f(x).
5. The composite α ∘ ψ is continuous. Each fibre is the preimage under ψ of a finite set, so it is a finite union of open fibres of ψ. Also (α ∘ ψ)(ι x) = α(s(φ(ι x))) = φ(ι x).
6. Both α ∘ ψ and φ are continuous homomorphisms G → A that agree on ι. Uniqueness in the universal property for A then gives α ∘ ψ = φ.

## Why the hypothesis is needed

Without freeness, the only way to lift φ through α is arithmetic. One route is to show that ℚ^ab has cohomological dimension at most 1, using class field theory and the vanishing of Brauer groups of its finite extensions. Another is to solve the embedding problems directly. Mathlib has neither tool. Freeness supplies the lifting from its universal property: set the lifts on the generators, then use uniqueness to check that the composite equals φ.

```lean
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly
solvable: continuous maps to a finite quotient `A` of `B` lift continuously through `B`. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite B] (α : B →* A), Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Result says that every finite embedding problem for G = Gal(ℚ̄/ℚ^ab) has a weak solution. For a profinite group that is the same as saying G is projective. The English says exactly this and is careful to separate it from the stronger statement that every finite group is a Galois group over ℚ^ab, which would need a surjective solution. It claims nothing beyond the Result.
- **From the wild part: no, for two reasons.**
  - (a) The step from the hypothesis is the textbook fact that free profinite groups are projective. Freeness is used only through its universal property, by choosing lifts on the generators. Any free profinite group would do; nothing about Shafarevich or ℚ^ab is involved. The Result is a direct special consequence of the hypothesis.
  - (b) The Result is already known without the hypothesis. This is from Serre's *Galois Cohomology*, II §3.3, which I'm citing from memory; the search didn't surface it. If K is a totally imaginary algebraic extension of ℚ whose degree is divisible by p^∞ for every prime p, then cd(K) ≤ 1. ℚ^ab qualifies because it contains ℚ^cyc. cd ≤ 1 is equivalent to the absolute Galois group being projective (Serre, GC I, Cor. 2 p. 58, as quoted in the search results). So G_{ℚ^ab} is unconditionally projective. That is also why Shafarevich's conjecture is plausible in the first place: projectivity is the known necessary condition, and the open part is freeness itself.
  - The "Why the hypothesis is needed" section admits this route, then argues the hypothesis is needed only because Mathlib lacks class field theory. That is a gap in the Lean library, not a mathematical dependence on the conjecture.
- **Novelty.** Free implies projective is standard (Fried–Jarden, *Field Arithmetic*, Ch. 22). Projectivity of G_{ℚ^ab}, i.e. cd(ℚ^ab) ≤ 1, is classical (Serre). I searched for "Galois group of Q^ab projective cohomological dimension 1 Serre". The search summary also claimed ℚ^ab is "not expected" to be projective. That claim is wrong and contradicts the Serre result above.
- **Verdict.** Not worth keeping: the Result is a known theorem, and the hypothesis is used only decoratively.

Sources:
- [Serre's theorem notes (Haran)](https://tau.ac.il/~haran/Papers/serres_thm.pdf)
- [Fields of dimension one algebraic over a global or local field need not be C1 (arXiv 1905.06701)](https://arxiv.org/pdf/1905.06701)
- [Cohomological dimension (Wikipedia)](https://Www.wikipedia.org/wiki/Cohomological_dimension)
- [Jarden, paper96](https://www.tau.ac.il/~jarden/Articles/paper96.pdf)
