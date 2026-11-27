# Shafarevich's conjecture makes every finite embedding problem over Q^ab weakly solvable

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-makes-every-finite-embedding-proble-try1.lean](031-shafarevich-s-conjecture-makes-every-finite-embedding-proble-try1.lean)

## Result
Let G be the absolute Galois group of Q^ab with its Krull topology. Take any finite Galois extension L/Q^ab, given as a continuous surjection φ : G → H onto a finite group H. Take any finite group H' with a surjection π : H' → H. Then φ lifts through π: there is a continuous homomorphism ψ : G → H' with π ∘ ψ = φ. In field terms, every finite group extension of Gal(L/Q^ab) is realized, at least weakly, by a Galois extension of Q^ab that contains L. This is the statement that G is a projective profinite group.

## How it follows from the hypothesis
1. Freeness gives a family ι : X → G converging to 1 with the universal property for finite groups.
2. Since π is surjective, choose a section s : H → H' with π ∘ s = id and s(1) = 1.
3. The kernel of φ is an open subgroup, because it is the preimage of {1}. So only finitely many ι x lie outside it. Therefore x ↦ φ(ι x) and x ↦ s(φ(ι x)) are both 1 for almost all x.
4. Applying the universal property to H' and s ∘ φ ∘ ι gives a continuous ψ : G → H' with ψ(ι x) = s(φ(ι x)).
5. π ∘ ψ is continuous, since each fibre is a finite union of fibres of ψ. It sends ι x to π(s(φ(ι x))) = φ(ι x).
6. The uniqueness half of the universal property, applied to H and φ ∘ ι, forces π ∘ ψ = φ.

## Why the hypothesis is needed
Without the hypothesis, the Result says that Gal(Q̄/Q^ab) has cohomological dimension at most 1. That is a deep arithmetic statement about Q^ab, and Mathlib has none of the class field theory or Galois cohomology needed to reach it. Freeness supplies all of it: a free profinite group can lift homomorphisms generator by generator, and uniqueness glues the lifts together. Freeness is used for existence (step 4) and for uniqueness (step 6).

```lean
/-- Every finite (weak) embedding problem for the absolute Galois group of `ℚ^ab` is solvable:
any continuous homomorphism onto a finite group lifts through any surjection of finite groups. -/
def Result : Prop :=
  ∀ (H H' : Type) [Group H] [Finite H] [Group H'] [Finite H'] (π : H' →* H),
    Function.Surjective π →
    ∀ φ : GalQAb →* H, (∀ h : H, IsOpen ((φ : GalQAb → H) ⁻¹' {h})) →
      ∃ ψ : GalQAb →* H', (∀ h' : H', IsOpen ((ψ : GalQAb → H') ⁻¹' {h'})) ∧
        π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result. One difference: the English takes φ to be a surjection, but the Lean statement allows any continuous φ : G →* H. So the Lean is slightly more general, and the English claims nothing beyond it. "Weakly solvable finite embedding problems" and "G is projective" are fair descriptions of Result. The gloss "realized by a Galois extension containing L" is loose, because ψ need not be surjective. The words "at least weakly" cover that.
- **FROM_WILD:** NO. Result says Gal(Q̄/Q^ab) is projective, which is the same as cd ≤ 1. That is already a theorem and does not depend on Shafarevich's conjecture. Serre's *Galois Cohomology* (II §3.3, Prop. 9) proves cd ≤ 1 for any totally imaginary algebraic extension K/Q whose local degrees are divisible by p^∞ for every p. Q^ab contains Q^cyc, so it satisfies this. Q^ab is also Hilbertian, and Shafarevich's conjecture is the open claim that projective plus Hilbertian here gives free. The conjecture's open content is exactly that extra step to freeness, and Result never uses it. Lifting through a free group is the textbook proof that free implies projective, so the hypothesis is only used in a decorative way. The write-up's "Why the hypothesis is needed" section is misleading. It argues that the Result is deep and out of reach without the hypothesis. But the Result is classical mathematics, and the conjecture only supplies a shortcut that suits Mathlib. The Result does not rest on the conjecture being true.
- **NOVELTY:** Both facts are known. Free profinite implies projective is a standard result (Fried–Jarden, *Field Arithmetic*, Ch. 22). The projectivity of G_{Q^ab}, i.e. cd ≤ 1, is classical (Serre). In the literature it is the standard known half of the Shafarevich conjecture. My search did not turn up a source that states cd(Q^ab) ≤ 1 outright. The citation above is from my knowledge of Serre's book, not from a fetched page. The search did confirm that cd ≤ 1 is equivalent to projective (Serre, *Galois Cohomology*, p. 58, Cor. 2).
- **Verdict:** Not worth keeping. The Result is a known theorem, and the hypothesis only adds a shortcut.

Sources:
- [Haran, "Serre's theorem" (tau.ac.il)](https://tau.ac.il/~haran/Papers/serres_thm.pdf)
- [Haran, cohomological dimension notes (tau.ac.il)](https://www.tau.ac.il/~haran/Papers/cohdim.pdf)
- [Jarden paper (tau.ac.il)](https://www.tau.ac.il/~jarden/Articles/paper96.pdf)
- [Wikipedia: Cohomological dimension](https://Www.wikipedia.org/wiki/Cohomological_dimension)
- [Wikipedia: Absolute Galois group](https://en.wikipedia.org/wiki/Absolute_Galois_group)
