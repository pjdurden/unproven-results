# The absolute Galois group of Q^ab is projective: every finite embedding problem over Q^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [031-the-absolute-galois-group-of-q-ab-is-projective-every-finite-try1.lean](031-the-absolute-galois-group-of-q-ab-is-projective-every-finite-try1.lean)

## Result

Write `G = Gal(Q̄ / Q^ab)`. For all finite groups `A`, `B`, every surjection `π : A ↠ B`, and every continuous homomorphism `φ : G → B` (`B` discrete), there is a continuous homomorphism `ψ : G → A` with `π ∘ ψ = φ`.

In Galois-theoretic language: given a finite Galois extension of `Q^ab` whose group is a quotient of `B`, cut out by `φ`, and any finite group `A` surjecting onto `B`, the extension can always be lifted along `A ↠ B` by a continuous `A`-valued cocharacter of the absolute Galois group. That is, `G` is a projective profinite group, so every finite embedding problem over `Q^ab` is weakly solvable, and `G` has cohomological dimension at most 1.

## How it follows from the hypothesis

1. Freeness supplies a set `X`, a map `ι : X → G` whose values lie in every open subgroup except finitely many, and for each finite group a bijection between continuous homomorphisms out of `G` and almost-trivial functions on `X`.
2. Given `φ : G → B` continuous, its kernel is the preimage of `{1}`, hence an open subgroup; therefore `{x | ι x ∉ ker φ}` is finite, i.e. `f := φ ∘ ι : X → B` has finite support.
3. Since `π` is onto, choose a set-theoretic section `s : B → A` normalized by `s 1 = 1` (send `1` to `1`, and every other `b` to some chosen preimage).
4. Normalization makes `g := s ∘ f : X → A` again almost trivial: wherever `f x = 1` we get `g x = s 1 = 1`.
5. Apply the universal property to the finite group `A` and the function `g`: it yields a continuous homomorphism `ψ : G → A` with `ψ (ι x) = s (f x)`.
6. The composite `π ∘ ψ` is continuous, because the preimage of a point is a union of preimages of points under `ψ`, and it satisfies `(π ∘ ψ)(ι x) = π (s (f x)) = f x`.
7. Both `φ` and `π ∘ ψ` are continuous homomorphisms `G → B` extending the same almost-trivial `f`; the uniqueness half of the universal property for `B` forces `π ∘ ψ = φ`.

## Why the hypothesis is needed

Nothing in Mathlib computes a single nontrivial continuous quotient of `Gal(Q̄ / Q^ab)`, so the lifting statement cannot be obtained by inspecting the field. More importantly, the statement is false for general absolute Galois groups: `Gal(Q̄/Q)` is not projective (it has elements of order 2, coming from complex conjugation, hence embedding problems with no weak solution), and `Gal(F̄/F)` for `F` a `p`-adic field is not projective either. Projectivity is exactly the half of freeness carried by the universal property: step 5 needs the existence clause for `A`, and step 7 needs the uniqueness clause for `B`. Only the free structure over `Q^ab` after adjoining all roots of unity makes both available; the result would fail if the group had any relations forced by a finite subgroup.

```lean
/-- A homomorphism into a group regarded as discrete is continuous exactly when the
preimage of every point is open. -/
def IsLocallyConstantHom {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- Projectivity of the absolute Galois group of `ℚ^ab`: every finite embedding problem
over `ℚ^ab` admits a weak solution. -/
def Result : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
    Function.Surjective π →
    ∀ φ : GalQAb →* B, IsLocallyConstantHom φ →
      ∃ ψ : GalQAb →* A, IsLocallyConstantHom ψ ∧ π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict:** do not keep. The result is a known unconditional theorem, so the conjecture adds nothing to its truth.

**MATCH**
- `Result` says that every surjection of finite groups π : A → B and every continuous φ : G → B admit a continuous ψ : G → A with π∘ψ = φ. That is the headline claim.
- ψ need not be surjective, which is correctly described as a "weak" solution. φ need not be surjective either, which is the standard form of projectivity.
- The added remark "cohomological dimension at most 1" is not in the Lean statement. It is equivalent to projectivity by a standard theorem (Gruenberg; Serre), so I treat it as a gloss and not an overclaim.
- "Cocharacter" is the wrong word; it should be "homomorphism".

**FROM_WILD**
- Projectivity of Gal(Q̄/Q^ab) is provable without Shafarevich's conjecture. The argument below is from my own knowledge (the standard reference is Serre, *Galois Cohomology*, Ch. II §3.3):
  1. Q^ab contains all roots of unity, so it is totally imaginary. At every finite place its local degree is divisible by p^∞ for every prime p.
  2. By class field theory, local Brauer invariants die in the limit. Hence Br(L) = 0 for every algebraic extension L of Q^ab.
  3. This gives cd(G) ≤ 1, which is equivalent to G being projective.
- The open part of the conjecture is the rest of freeness: proper (surjective) solutions to embedding problems, in particular split ones. `Result` does not touch this.
- The proof is also the textbook argument that any free profinite group is projective. Nothing about Q^ab is used, so the hypothesis is only instantiated at G.
- The section "Why the hypothesis is needed" is wrong where it matters. It says only the free structure makes the lifting available, but the Brauer group argument gives it directly. The Gal(Q̄/Q) and p-adic examples are correct, but they only show that projectivity fails for other fields. That Mathlib lacks the theorem does not make it open.

**NOVELTY**
- I ran three web searches, on:
  - projectivity and cohomological dimension of the absolute Galois group of Q^ab
  - Serre II.3.3, cd ≤ 1 and Brauer groups
  - projectivity, embedding problems and Shafarevich's conjecture in Harbater's surveys
- I read the search summaries, not the full papers. The second search did not surface Serre's passage itself, so that citation is from memory.
- According to the summaries, Harbater's notes say Q^ab is already known to be projective, so freeness reduces to quasi-freeness (every finite split embedding problem having enough proper solutions). They also say the conjecture remains open for number fields.
- Sources:
  - [Harbater, survey notes (sc1.pdf)](https://www2.math.upenn.edu/~harbater/sc1.pdf)
  - [Harbater, On function fields with free absolute Galois groups](https://arxiv.org/pdf/math/0608584)
  - [Harbater, Free absolute Galois groups](https://www2.math.upenn.edu/~hartmann/galois/harbater.html)
  - [Encyclopedia of Mathematics, Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
