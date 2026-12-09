# Freeness of Gal(Q̄/Q^ab) implies it is projective: every finite embedding problem over Q^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [031-freeness-of-gal-q-q-ab-implies-it-is-projective-every-finite-try1.lean](031-freeness-of-gal-q-q-ab-implies-it-is-projective-every-finite-try1.lean)

## Result
Let G = Gal(Q̄/Q^ab) with its Krull topology. Take any surjection α : B → A of finite groups and any continuous homomorphism φ : G → A, where "continuous" means every fibre is open. Then φ lifts through α: there is a continuous homomorphism ψ : G → B with α ∘ ψ = φ.

In field terms: suppose L/Q^ab is a finite Galois extension with group A, and B is any finite group extension of A. Then the corresponding embedding problem always has a weak solution. In profinite-group terms, G is a projective profinite group, which is the same as having cohomological dimension at most 1.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a set X and a map ι : X → G. Every open subgroup of G contains all but finitely many ι x. For each finite group H and each finitely supported f : X → H, there is exactly one continuous homomorphism G → H that extends f.
2. Since α is surjective, pick a section s : A → B with α ∘ s = id and s(1) = 1.
3. The kernel of φ is the fibre over 1, so it is an open subgroup. By step 1, only finitely many x have φ(ι x) ≠ 1.
4. Define f(x) = s(φ(ι x)) in B. Because s(1) = 1, f is supported inside the finite set from step 3. Freeness then gives a continuous ψ : G → B with ψ(ι x) = f(x).
5. The composite α ∘ ψ is continuous: if α(ψ g) = a, then the fibre of ψ through g is an open neighbourhood of g on which α ∘ ψ still equals a.
6. Both α ∘ ψ and φ are continuous homomorphisms G → A that send each ι x to φ(ι x). That map X → A is finitely supported, so the uniqueness part of freeness (with H = A) forces α ∘ ψ = φ.

## Why the hypothesis is needed
The lift is built entirely from the free generators converging to 1 and from the uniqueness clause of the universal property. Proving projectivity of Gal(Q̄/Q^ab) without the hypothesis would mean showing that Q^ab has cohomological dimension at most 1. That needs deep arithmetic input, such as the vanishing of Brauer groups of all finite extensions of Q^ab, and none of it is available from Mathlib's definition of Q^ab. With the hypothesis, the arithmetic is replaced by a purely group-theoretic argument.

```lean
/-- Projectivity of `Gal(Q̄/Q^ab)`: every finite embedding problem
`α : B ↠ A`, `φ : G → A` continuous, has a continuous weak solution. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says exactly what the Lean `Result` says. For every surjection α : B ↠ A of finite groups and every continuous φ : G → A, there is a continuous ψ : G → B with α ∘ ψ = φ. That is projectivity of G = Gal(Q̄/Q^ab), stated as weak solvability of finite embedding problems. The side remark "projective ⇔ cd ≤ 1" is a standard equivalence (Serre, *Galois Cohomology*, I §5.9 / I §3.4) and does not change what is claimed. `QAb`, the supremum of the abelian Galois subextensions, is a faithful model of Q^ab.
- **Why FROM_WILD is NO.**
  1. **It is a textbook special case.** Every free profinite group is projective. The proof given is the standard one: lift the generators through a set-theoretic section, then use the uniqueness of the extension. Deriving Result from Hypothesis only weakens a universal property.
  2. **It is already true without the hypothesis.** It is classical that cd(Q^ab) = 1. Q^ab is totally imaginary (it contains i, so complex conjugation is *not* in Gal(Q̄/Q^ab)), and every completion contains the cyclotomic ℓ^∞-extensions. So all Brauer groups of finite extensions vanish, and Serre, *Galois Cohomology*, II §3.3 gives cd_ℓ ≤ 1 for every ℓ. So Gal(Q̄/Q^ab) is projective unconditionally. The open part of Shafarevich's conjecture is exactly the step from projective to free (Iwasawa proved the prosolvable version). The "Why the hypothesis is needed" section is therefore wrong: the "deep arithmetic input" it describes is classical and settles the claim with no hypothesis. The result is "new" only in the sense that Mathlib can't derive it yet. As mathematics it is known.
  3. **A false objection to discard.** My search tool's summary claimed complex conjugation lies in Gal(Q̄/Q^ab), which would make projectivity fail. That claim is false, because conjugation moves i ∈ Q^ab.
- **Novelty.** Projectivity (cd = 1) of Gal(Q̄/Q^ab) is standard. "Free ⇒ projective" is in every textbook on profinite groups (Fried–Jarden, *Field Arithmetic*; Ribes–Zalesskii).
- **Verdict.** Not worth keeping. The hypothesis is used only through a trivial special case, and the conclusion is already a known unconditional theorem.

Sources:
- [Absolute Galois group (Wikipedia)](https://en.wikipedia.org/wiki/Absolute_Galois_group)
- [Cohomological dimension (Wikipedia)](https://Www.wikipedia.org/wiki/Cohomological_dimension)
- [Haran, cohomological dimension notes](https://www.tau.ac.il/~haran/Papers/cohdim.pdf)
- [Haran, Serre's theorem](https://tau.ac.il/~haran/Papers/serres_thm.pdf)
- [Jarden, paper 96 (free Gal(K(x)^ab), mentions Shafarevich)](https://www.tau.ac.il/~jarden/Articles/paper96.pdf)
