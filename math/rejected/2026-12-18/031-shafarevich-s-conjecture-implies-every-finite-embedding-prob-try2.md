# Shafarevich's conjecture implies every finite embedding problem over Q^ab has a proper solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try2.lean](031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try2.lean)

## Result
Let G = Gal(Q̄/Q^ab) with its Krull topology. Suppose G has infinitely many continuous homomorphisms to the group of order 2. This is a classical fact: Q^ab has infinitely many quadratic extensions, for example Q^ab(p^{1/4}) for distinct primes p.

Then every finite embedding problem for G has a **proper** solution. Let φ : G ↠ A be a continuous surjection onto a finite group, and let α : B ↠ A be a surjection of finite groups. Then there is a continuous **surjection** ψ : G ↠ B with α ∘ ψ = φ.

In field terms: every Galois extension of Q^ab with group A sits inside a Galois extension with group B, for every finite group B that maps onto A. Without the hypothesis, only weak solutions are known, where ψ need not be surjective; these come from cd(Q^ab) ≤ 1. Whether proper solutions always exist is open. Iwasawa's criterion says this property, together with countable rank, is equivalent to G being free. So it is the arithmetic core of the conjecture.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a family ι : X → G converging to 1 such that every finitely supported map X → H, with H finite, extends to exactly one continuous homomorphism G → H.
2. **X is infinite.** Suppose X were finite. By uniqueness of extensions, the map χ ↦ χ ∘ ι from continuous χ : G → C₂ to maps X → C₂ is injective. The target is finite, so there would be only finitely many such χ, which contradicts the assumption.
3. The fibres of φ are open, so ker φ is an open subgroup. Hence S = {x : φ(ι x) ≠ 1} is finite, and its complement is infinite.
4. Choose an injective map e from the finite group ker α into X \ S.
5. Define f : X → B by:
   - f(e k) = k;
   - f(x) = 1 if x is not in S and not in the range of e;
   - otherwise f(x) is a chosen preimage of φ(ι x) under α.

   Then α(f x) = φ(ι x) for every x, and f has finite support, contained in S ∪ range e.
6. Freeness gives a continuous ψ : G → B with ψ ∘ ι = f.
7. α ∘ ψ is continuous, because each of its fibres is a union of fibres of ψ. It agrees with φ on ι, so uniqueness of the extension gives α ∘ ψ = φ.
8. **ψ is surjective.** Take b ∈ B. Choose g with φ(g) = α(b), and set k = ψ(g)⁻¹ b, which lies in ker α. Then ψ(g · ι(e k)) = ψ(g) · k = b.

## Why the hypothesis is needed
Without the hypothesis, the only known fact is that G is projective (cd ≤ 1). That gives weak solutions only. Projective groups such as Ẑ or Z_p have many proper embedding problems with no solution, so projectivity alone cannot give this Result. The Result asks for a proper solution to every finite embedding problem. That is exactly the open part of Shafarevich's conjecture: G has countable rank, so by Iwasawa's criterion this property is equivalent to G being free.

The proof uses freeness in two places:
- uniqueness of extensions, which forces X to be infinite and pins down α ∘ ψ;
- the free choice of images for the generators, which puts all of ker α into the image of ψ.

```lean
/-- A homomorphism from a topological group to a finite group is continuous, for the
discrete topology on the target, exactly when all its fibres are open. -/
def ContHom {G H : Type} [Group G] [TopologicalSpace G] [Group H] (φ : G →* H) : Prop :=
  ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})

/-- If `Gal(Q̄/ℚ^ab)` has infinitely many continuous characters of order two (a classical
fact), then every finite embedding problem for it is properly solvable: every continuous
surjection onto `A` lifts to a continuous surjection onto `B` through any `B ↠ A`. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | ContHom χ} →
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (α : B →* A),
    Function.Surjective α →
    ∀ φ : GalQAb →* A, ContHom φ → Function.Surjective φ →
      ∃ ψ : GalQAb →* B, ContHom ψ ∧ Function.Surjective ψ ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** The English text says the same thing as the Lean `Result`. Both assume infinitely many continuous C₂-characters, and both conclude that every finite embedding problem (continuous φ : G ↠ A, α : B ↠ A) has a continuous surjective ψ with α∘ψ = φ. The C₂ premise is known to hold (Q^ab has infinitely many quadratic extensions), so it adds nothing. It only rules out finite rank. The English does not claim more than the Lean states.

**On FROM_WILD: NO, because this restates the hypothesis.**
- `Result` is the property "every finite embedding problem is properly solvable," which Fried–Jarden call ω-free. The writeup says this itself: G = Gal(Q̄/Q^ab) is known to have countable rank, because Q^ab is countable. By Iwasawa's criterion (1953), a profinite group of countable rank is ω-free exactly when it is the free profinite group F̂_ω.
- So, modulo known mathematics, `Result` is equivalent to `Hypothesis`. That makes it a restatement of the conjecture, not a consequence that depends on it.
- The direction actually proved, "free of infinite rank ⇒ ω-free," is a standard textbook lemma (Fried–Jarden, *Field Arithmetic*, ch. 17/25). The argument is the usual one: send fresh generators onto ker α.
- Nothing about Q^ab enters the proof except the known infinitude of C₂-characters. The conjecture is used only as the bare statement "G is free," and the rest is generic group theory.
- The writeup frames `Result` as "the arithmetic core of the conjecture." That framing concedes it is the conjecture in Iwasawa form.

**On NOVELTY: KNOWN.**
- Iwasawa's characterization of F̂_ω, and the fact that infinitely generated free profinite groups are ω-free, are classical. The search results state both, e.g. Jarden's papers and Harbater's survey.
- The equivalence of Shafarevich's conjecture with ω-freeness of Gal(Q^ab) is the standard formulation in the field-arithmetic literature. It also appears in the Wikipedia source the hypothesis cites.
- The search did not turn up a page about Q^ab specifically. The general facts are enough to classify this as known.

**Verdict:** not worth keeping. It is a textbook lemma applied to the hypothesis, and it gives a statement equivalent to the hypothesis itself.

Sources:
- https://en.wikipedia.org/wiki/Absolute_Galois_group
- [tau.ac.il paper61](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
- [tau.ac.il paper99](https://www.tau.ac.il/~jarden/Articles/paper99.pdf)
- [Harbater, AOF](https://www2.math.upenn.edu/~harbater/AOF.pdf)
- [Embedding problems and open subgroups](https://arxiv.org/pdf/0912.1164)
- [Embedding problems for subgroups of the fundamental group](https://arxiv.org/pdf/0912.4996)
