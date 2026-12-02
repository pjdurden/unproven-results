# Freeness of Gal(ℚ̄/ℚ^ab) implies every finite embedding problem over ℚ^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [031-freeness-of-gal-ab-implies-every-finite-embedding-problem-ov-try1.lean](031-freeness-of-gal-ab-implies-every-finite-embedding-problem-ov-try1.lean)

## Result
Let G be the absolute Galois group of ℚ^ab with its Krull topology. Take any surjective homomorphism of finite groups π : B → A and any continuous homomorphism φ : G → A, with A discrete. Then φ lifts through π: there is a continuous homomorphism ψ : G → B with π ∘ ψ = φ.

In field terms: suppose L/ℚ^ab is a finite Galois extension with group A, and B is any finite group extension of A. Then the extension problem "embed L into a B-extension" always has a weak solution. Equivalently, G is a projective profinite group.

## How it follows from the hypothesis
1. Freeness gives a generating family ι : X → G with three properties: every open subgroup contains ι x for all but finitely many x; the image of ι is dense; and the universal property holds for finite targets.
2. The kernel of φ is φ⁻¹{1}. This set is open, so by step 1 only finitely many x have φ(ι x) ≠ 1.
3. Define f : X → B by f x = 1 when φ(ι x) = 1, and f x = some chosen preimage of φ(ι x) under π otherwise. This uses surjectivity of π. Then π(f x) = φ(ι x) for every x, and f x = 1 for all but finitely many x.
4. The universal property applied to (B, f) gives a continuous homomorphism ψ : G → B with ψ(ι x) = f x.
5. The composite π ∘ ψ is continuous, because the preimage of any subset of B is a union of open fibers of ψ. It also satisfies (π ∘ ψ)(ι x) = φ(ι x).
6. The map φ itself is continuous and sends ι x to φ(ι x). The uniqueness half of the universal property, applied to (A, x ↦ φ(ι x)), therefore forces π ∘ ψ = φ.

## Why the hypothesis is needed
Without the hypothesis, this lifting property is a strong arithmetic statement: it says Gal(ℚ̄/ℚ^ab) has cohomological dimension at most 1. Proving it unconditionally needs deep arithmetic input, namely class field theory for the finite extensions of ℚ^ab. None of that is available in Mathlib. The general profinite-group theory in Mathlib cannot decide which finite embedding problems over ℚ^ab are solvable. In the proof above, the hypothesis supplies everything: the existence of the lift comes from the existence half of the universal property, and the fact that the lift is compatible with φ comes from the uniqueness half.

```lean
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` has a weak
solution: continuous homomorphisms to a finite group lift through any surjection. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : B →* A),
    Function.Surjective π →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is already a known theorem, proved without the hypothesis, and the derivation is the standard textbook fact that free implies projective.

- **Match.** The English claim says what the Lean `Result` says: every finite embedding problem for G = Gal(ℚ̄/ℚ^ab) with A, B finite and π surjective has a weak solution, i.e. G is projective. Its added remark that this is "equivalently, G is projective" is right. The Lean definitions of QAb and IsFreeProfinite also look like faithful models.

- **Not from the wild part.** The "Why the hypothesis is needed" section is false. It calls unconditional projectivity a deep statement that is out of reach, but it is a classical theorem. cd(G_{ℚ^ab}) ≤ 1 is Serre, *Galois Cohomology*, Ch. II §3.3, Prop. 9. Iwasawa proved the same for the maximal abelian and maximal cyclotomic extensions of any global field. Serre's Ch. I, Props. 16 and 45 show that cd ≤ 1 is the same as being projective. So the Result is known mathematics. It is Mathlib that lacks it, not mathematics.
  - The proof also adds nothing. Free profinite groups are projective; this is the standard first property of free profinite groups (Fried–Jarden, *Field Arithmetic*; Ribes–Zalesskii). The argument here is the usual one: use the universal property to lift the generators, then use uniqueness to get compatibility. It works for any free profinite group and never uses the strong part of Shafarevich's conjecture, which is countable rank and solving embedding problems with proper (surjective) solutions.
  - In fact Harbater's survey cites projectivity of G_{ℚ^ab} as the known weaker result that is consistent with the conjecture. That puts the Result on the "already known" side.

- **Novelty.** KNOWN: Serre Ch. II Prop. 9 and Iwasawa, both cited in the sources below. I searched for "Q^ab cohomological dimension 1 absolute Galois group projective Serre maximal cyclotomic extension". The results confirm the theorem and that the full freeness conjecture is still open.

Sources:
- [Harbater, "On function fields with free absolute Galois groups" (cites Serre Ch. II Prop. 9 for projectivity of G_{ℚ^ab})](https://www2.math.upenn.edu/~harbater/freegal.pdf)
- [Encyclopedia of Mathematics: Shafarevich conjecture (Iwasawa's result for K^ab and K^cycl of a global field)](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
- [Harbater, sc1.pdf](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Jarden, paper96](https://www.tau.ac.il/~jarden/Articles/paper96.pdf)
- [arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
