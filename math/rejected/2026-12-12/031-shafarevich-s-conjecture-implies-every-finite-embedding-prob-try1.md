# Shafarevich's conjecture implies every finite embedding problem over Q^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try1.lean](031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try1.lean)

## Result
Take a surjection of finite groups π : A → B and a continuous homomorphism φ : Gal(Q̄/Q^ab) → B. Then φ lifts through π: there is a continuous homomorphism ψ : Gal(Q̄/Q^ab) → A with π ∘ ψ = φ. In other words, Gal(Q̄/Q^ab) is a projective profinite group. In Galois-theoretic terms: every finite Galois extension L/Q^ab with group B embeds into a Galois extension M/Q^ab, with Galois group mapping to A compatibly. M/Q^ab can be taken to be the extension cut out by ψ.

## How it follows from the hypothesis
1. Unfold freeness. We get a set X, a map ι : X → G (G = Gal(Q̄/Q^ab)), cofinite convergence of ι to 1, and the universal property for finite groups.
2. Choose a set-theoretic section s : B → A of π with s(1) = 1. It uses `Function.surjInv` away from 1.
3. The kernel of φ is φ⁻¹{1}, so it is an open subgroup. By convergence, only finitely many ι x lie outside it.
4. Set f(x) = s(φ(ι x)). If ι x ∈ ker φ then f(x) = s(1) = 1, so f is 1 for almost all x. The universal property for A gives a continuous ψ with ψ(ι x) = f(x).
5. π ∘ ψ is continuous: each fibre is a union of fibres of ψ, which are open. On generators, π(ψ(ι x)) = π(s(φ(ι x))) = φ(ι x).
6. φ itself also satisfies these conditions, and φ ∘ ι is cofinitely 1 by step 3. So the uniqueness part of the universal property for B forces π ∘ ψ = φ.

## Why the hypothesis is needed
Nothing in the frozen definitions says anything about the arithmetic of Q^ab. The universal property, and especially its uniqueness clause, is what lets us build the lift and identify π ∘ ψ with φ. Classically, projectivity of Gal(Q̄/Q^ab) is the statement that Q^ab has cohomological dimension at most 1. That statement is known unconditionally, but only through class field theory: Brauer groups of finite extensions of Q^ab vanish. Mathlib has none of that. So inside Mathlib the free-profinite hypothesis is the only route to the result.

```lean
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly
solvable: continuous maps to a finite quotient lift continuously through any surjection. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
    Function.Surjective π →
    ∀ φ : GalQAb →* B, (∀ b : B, IsOpen ((φ : GalQAb → B) ⁻¹' {b})) →
      ∃ ψ : GalQAb →* A, (∀ a : A, IsOpen ((ψ : GalQAb → A) ⁻¹' {a})) ∧ π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` says that every continuous homomorphism from G_{Q^ab} to a finite group B lifts through any surjection A → B. That is exactly what it means for G_{Q^ab} to be a projective profinite group, which is what the English says. The Galois-theoretic wording ("L/Q^ab with group B embeds into M…") is loose, because φ need not be surjective. Still, "weak solution of finite embedding problems" is the standard name for this property, so the English does not claim more than the Lean.
- **FROM_WILD:** NO, for two separate reasons.
  - *The hypothesis does no special work.* Every free profinite group is projective. This is a textbook fact (Fried–Jarden, *Field Arithmetic*; Ribes–Zalesskii). The proof here is that standard argument: pick a set-theoretic section, use the universal property, then uniqueness. Nothing in it uses anything about Q^ab. The result is a formal consequence of the definition of freeness, i.e. a special case of the hypothesis.
  - *The result is already known without the conjecture.* G_{Q^ab} has cohomological dimension ≤ 1 (Serre, *Galois Cohomology*, Ch. II, Prop. 9), and cd ≤ 1 is equivalent to projectivity (Serre, Ch. I, Props. 16 and 45). Harbater's survey states outright that this "weakening" of Shafarevich's conjecture is known. Saying "Mathlib lacks class field theory" is a gap in the library, not a reason to call the math new. The submission even concedes the result is known unconditionally.
- **NOVELTY:** The result is a known theorem. The real content of the conjecture lies beyond it: by Iwasawa's theorem, Shafarevich's conjecture would also need every finite embedding problem to be *properly* solvable (surjective lifts), not just weakly.
- **Verdict:** Not worth keeping. It is a decorative use of the hypothesis to prove a known unconditional theorem.

Sources:
- [Harbater, "On function fields with free absolute Galois groups"](https://www2.math.upenn.edu/~harbater/freegal.pdf)
- [Harbater, sc1.pdf](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Encyclopedia of Math: Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
- [Jarden, paper96](https://www.tau.ac.il/~jarden/Articles/paper96.pdf)
- [arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
