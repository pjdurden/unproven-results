# Shafarevich's conjecture implies every finite embedding problem over ℚ^ab has a surjective solution, assuming G is not finitely generated

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try2.lean](031-shafarevich-s-conjecture-implies-every-finite-embedding-prob-try2.lean)

## Result
Let G be the absolute Galois group of ℚ^ab. Assume G is not topologically finitely generated. Then every finite embedding problem for G has a proper solution. In detail: take finite groups A and B, a surjection α : B → A, and a continuous surjection φ : G → A. Then there is a continuous **surjection** ψ : G → B with α ∘ ψ = φ.

In Galois terms: let L/ℚ^ab be a finite Galois extension with group A, and let B be any finite group extension of A. Then L embeds in a Galois extension M/ℚ^ab with Gal(M/ℚ^ab) ≅ B, and restriction from M to L matches α. The side premise is a known fact about ℚ^ab, since ℚ^ab has infinitely many independent quadratic extensions. It is stated as a premise only so that the proof does not have to formalize that fact.

## How it follows from the hypothesis
1. Unpack freeness. This gives a generating map ι : X → G that converges to 1, and the universal property for finite groups.
2. X is infinite. If X were finite, the finite set ι(X) would topologically generate G, which the side premise rules out.
3. ker φ is open, so ι sends only a finite set S ⊆ X outside ker φ.
4. X \ S is infinite, so there is an injection e : B ↪ X \ S.
5. Define f : X → B as follows. On S, f(x) is a chosen α-lift of φ(ι x). At e(k), for k in ker α, f(e(k)) = k. Everywhere else, f(x) = 1. Then α ∘ f = φ ∘ ι, and f is 1 outside a finite set.
6. By the universal property, f extends to a continuous ψ : G → B.
7. α ∘ ψ and φ are both continuous and agree on ι. By uniqueness in the universal property, α ∘ ψ = φ.
8. ψ is surjective. Take b in B and pick g with φ(g) = α(b). Then k = ψ(g)⁻¹b lies in ker α, and k = ψ(ι(e k)). So b = ψ(g · ι(e k)).

## Why the hypothesis is needed
Without freeness, the known results only give weak solutions, because G is projective (Serre: cd(ℚ^ab) ≤ 1). The Result asks for surjective solutions. Taking A trivial already gives the inverse Galois problem over ℚ^ab: every finite group would be a Galois group over ℚ^ab. That is open. The Result is stronger still, because it also lets you prescribe a Galois subextension and the way it sits inside the larger one. The freeness hypothesis supplies the infinitely many "unused" free generators, and they are what makes ψ surjective.

```lean
/-- Proper solvability of finite embedding problems for `Gal(ℚ̄/ℚ^ab)`, provided it is not
topologically finitely generated: continuous surjections onto a finite quotient `A` of `B`
lift to continuous surjections onto `B`. -/
def Result : Prop :=
  (¬ ∃ s : Finset GalQAb,
      closure ((Subgroup.closure (s : Set GalQAb) : Subgroup GalQAb) : Set GalQAb) = Set.univ) →
  ∀ (A B : Type) [Group A] [Group B] [Finite B] (α : B →* A), Function.Surjective α →
    ∀ φ : GalQAb →* A, (∀ a : A, IsOpen ((φ : GalQAb → A) ⁻¹' {a})) → Function.Surjective φ →
      ∃ ψ : GalQAb →* B, (∀ b : B, IsOpen ((ψ : GalQAb → B) ⁻¹' {b})) ∧
        Function.Surjective ψ ∧ α.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what the Lean `Result` says. It assumes G = Gal(ℚ̄/ℚ^ab) is not topologically finitely generated. Then for any finite B, any surjection α : B → A, and any continuous surjection φ : G → A, there is a continuous surjection ψ : G → B with α∘ψ = φ. In Lean, A is not declared finite, but it is the image of the finite group B, so it is finite anyway. Continuity is stated as "every fibre is open", which is the right condition for a map to a finite discrete group. I found no case where the English says more or less than the Lean.
- **From the wild part: no.** The Result is a well-known property of free profinite groups, and in this setting it is just another way of stating the hypothesis:
  - Every free profinite group of infinite rank has all of its finite embedding problems properly solvable. This is standard material (Fried–Jarden, *Field Arithmetic*, Ch. 17 and 25). The 8-step argument in the claim is the usual proof: use the extra generators to make ψ surjective.
  - The converse direction is Iwasawa's criterion: a profinite group of countable rank is free exactly when every finite embedding problem for it has a proper solution. G has countable rank, and the side premise (G is not finitely generated) is a known fact.
  - So for G, Result ⇔ Hypothesis, given known mathematics. The Result is the conjecture restated through Iwasawa's criterion, not a new consequence. In the literature, Shafarevich's conjecture is routinely given in exactly this form: "every finite embedding problem for G_{ℚ^ab} is properly solvable".
  - The "why the hypothesis is needed" section is correct that the Result cannot be proved without the conjecture. But that is because the Result is the conjecture, not a step beyond it.
- **Novelty.** This is textbook material.
  - The Iwasawa criterion and its equivalence with Shafarevich's conjecture for ℚ^ab appear in Harbater's survey and in Jarden's papers.
  - Iwasawa's theorem proves the solvable case, with free prosolvable quotient.
  - I ran one search: "Iwasawa criterion free profinite group countable rank embedding problems properly solvable Shafarevich conjecture Q^ab".
- **Verdict.** Not worth keeping. It is correct, but it is a known equivalent form of the hypothesis.

Sources:
- [Harbater, survey on Galois groups / Shafarevich conjecture (sc1.pdf)](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Harbater, free Galois groups (freegal.pdf)](https://www2.math.upenn.edu/~harbater/freegal.pdf)
- [Harbater–Stevenson, semi-free / quasi-free profinite groups](https://www2.math.upenn.edu/~harbater/semifree.pdf)
- [Jarden, paper61 (tau.ac.il)](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
- [arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
