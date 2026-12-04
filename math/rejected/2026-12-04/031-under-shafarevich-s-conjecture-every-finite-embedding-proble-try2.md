# Under Shafarevich's conjecture, every finite embedding problem over Q^ab is solvable (given infinitely many quadratic extensions)

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [031-under-shafarevich-s-conjecture-every-finite-embedding-proble-try2.lean](031-under-shafarevich-s-conjecture-every-finite-embedding-proble-try2.lean)

## Result

Assume Q^ab has infinitely many quadratic extensions. In group terms, this means there are infinitely many continuous homomorphisms Gal(Q̄/Q^ab) → Z/2. This fact holds unconditionally (for example Q^ab(p^{1/4}) for the primes p), but Mathlib does not have it, so it appears as a premise.

Under that premise, every finite embedding problem for Q^ab has a proper solution:

- Let A and B be finite groups and α : B ↠ A a surjection.
- Let φ : Gal(Q̄/Q^ab) ↠ A be any continuous surjection, that is, any Galois extension L/Q^ab with group A.

Then there is a continuous surjection ψ : Gal(Q̄/Q^ab) ↠ B with α ∘ ψ = φ. In field terms, L sits inside a Galois extension M/Q^ab with Gal(M/Q^ab) ≅ B, and restriction from M to L matches α.

Taking A = 1 recovers "every finite group is a Galois group over Q^ab". The result is strictly stronger: it says every existing extension can be enlarged along any group extension B ↠ A.

## How it follows from the hypothesis

1. Unpack freeness. Gal(Q̄/Q^ab) has a set of generators ι : X → G that converge to 1. Any finitely supported map from X to a finite group H extends to exactly one continuous homomorphism G → H.
2. X is infinite. If X were finite, the map χ ↦ χ ∘ ι from continuous homomorphisms G → Z/2 into the finite set (X → Z/2) would be injective, by the uniqueness part of the universal property. That would allow only finitely many such χ, which contradicts the premise.
3. φ ∘ ι has finite support. The kernel of φ is the fibre over 1, so it is open. By convergence, S = {x | φ(ι x) ≠ 1} is finite.
4. Spare generators. The complement of S is infinite, so there is an injection e from ker α into X \ S.
5. Choose the images of the generators, f : X → B:
   - For x with φ(ι x) ≠ 1, take a fixed preimage of φ(ι x) under α.
   - For x = e(k), take k.
   - Everywhere else, take 1.

   Then f has finite support (inside S ∪ range e), and α(f x) = φ(ι x) for every x.
6. Freeness gives a continuous ψ : G → B with ψ(ι x) = f x.
7. α ∘ ψ = φ. The map α ∘ ψ is continuous, because a preimage under ψ is a union of open fibres. It agrees with φ on the generators, so uniqueness in the universal property (for A) forces α ∘ ψ = φ.
8. ψ is surjective. Take b ∈ B and pick g with φ(g) = α(b). Then k = ψ(g)⁻¹ b lies in ker α, and ψ(g · ι(e k)) = ψ(g) · k = b.

## Why the hypothesis is needed

The premise about quadratic extensions is a known unconditional fact. Even its weakest consequence, the case A = 1 (every finite group is a Galois group over Q^ab), is an open problem. The full statement is the embedding property, which by Iwasawa's criterion is close to equivalent to freeness of countable rank. Projectivity of Gal(Q̄/Q^ab), which is known, only gives weak solutions: homomorphisms that need not be onto. Surjectivity in step 8 needs generators that can be sent anywhere independently of each other, and that comes only from freeness.

```lean
/-- A homomorphism out of `Gal(ℚ̄/ℚ^ab)` into a discrete group is continuous. -/
def IsContinuousHom {A : Type} [Group A] (φ : GalQAb →* A) : Prop :=
  ∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})

/-- If `ℚ^ab` has infinitely many quadratic characters, then every finite embedding problem
for `ℚ^ab` has a proper (surjective) solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | IsContinuousHom χ} →
  ∀ (A B : Type) [Group A] [Finite A] [Group B] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, IsContinuousHom φ → Function.Surjective φ →
      ∃ ψ : GalQAb →* B, IsContinuousHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. It says "under Shafarevich's conjecture" because the formal statement is Hypothesis → Result. The premise about infinitely many quadratic characters is stated as a premise and flagged as known to be true. Continuity is defined as "every fibre is open", which is the right notion for maps into a discrete finite group. The claim that A = 1 gives "every finite group is a Galois group over Q^ab" is correct. Calling Result "strictly stronger" is mild puffery, not a mismatch.
- **FROM_WILD: NO, because Result is a restatement of the hypothesis.** The proof does use freeness in an essential way (step 8 needs spare free generators). But Result is exactly the embedding property: every finite embedding problem has a proper (surjective) solution. Gal(Q̄/Q^ab) has countable rank, since Q̄ is countable. For groups of countable rank, Iwasawa's criterion says the embedding property together with infinite rank is equivalent to being free of rank ℵ₀. The premise and known facts supply the infinite rank. So under known mathematics, Result ⇔ Hypothesis. The submission says as much itself ("close to equivalent to freeness of countable rank"). This is one direction of a textbook characterisation, not a new consequence of the wild hypothesis.
- **NOVELTY: KNOWN.** That free profinite groups of infinite rank solve every finite embedding problem properly is standard. It is the easy direction of Iwasawa's criterion, covered in Fried–Jarden's *Field Arithmetic* (chapters on free profinite groups and ω-free groups). Surveys of the Shafarevich conjecture describe it in exactly these terms. The solvable-kernel case has been known unconditionally since Iwasawa (1953). Search: "Iwasawa criterion free profinite group countable rank every finite embedding problem solvable Shafarevich conjecture Q^ab". Relevant sources: https://www.tau.ac.il/~jarden/Articles/paper61.pdf , https://www.tau.ac.il/~jarden/Articles/paper99.pdf , https://www2.math.upenn.edu/~harbater/sc1.pdf , https://www2.math.upenn.edu/~harbater/semifree.pdf , https://www.tau.ac.il/~haran/Papers/freer.pdf , https://arxiv.org/pdf/math/0608584
- **Verdict:** not worth keeping. It is a correct formalisation of a standard equivalent form of the conjecture, but not a new consequence.

Sources:
- [Jarden, paper61](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
- [Jarden, paper99](https://www.tau.ac.il/~jarden/Articles/paper99.pdf)
- [Harbater, Shafarevich conjecture (sc1)](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Harbater, semi-free](https://www2.math.upenn.edu/~harbater/semifree.pdf)
- [Haran, freer](https://www.tau.ac.il/~haran/Papers/freer.pdf)
- [arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
