# Conditional on Shafarevich's conjecture, every finite embedding problem over Q^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [031-conditional-on-shafarevich-s-conjecture-every-finite-embeddi-try1.lean](031-conditional-on-shafarevich-s-conjecture-every-finite-embeddi-try1.lean)

## Result
Write G for the absolute Galois group of Q^ab with its Krull topology. Take any surjection of finite groups π : H' → H and any continuous homomorphism φ : G → H. Then there is a continuous homomorphism ψ : G → H' with π ∘ ψ = φ. In other words, G is a projective profinite group.

In field terms: suppose a finite Galois extension L/Q^ab has group H, and H is a quotient of some finite group H'. Then L embeds in a Galois extension of Q^ab whose group maps onto H through a subgroup of H'. Every finite embedding problem over Q^ab therefore has a weak solution. This property is equivalent to Q^ab having cohomological dimension at most 1.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives a set X, a map ι : X → G that converges to 1, and the universal property for finite groups.
2. The kernel of φ is the preimage of {1}, so it is an open subgroup. Since ι converges to 1, φ(ι x) = 1 for all but finitely many x.
3. Surjectivity of π gives a section s. Define f(x) = 1 when φ(ι x) = 1, and f(x) = s(φ(ι x)) otherwise. Then π(f x) = φ(ι x) for every x, and f has finite support.
4. The universal property for H' and f gives a continuous ψ : G → H' with ψ(ι x) = f(x).
5. ψ is continuous into a discrete group, so the preimage of every set is open. In particular π ∘ ψ is continuous.
6. Both π ∘ ψ and φ are continuous homomorphisms G → H that agree with x ↦ φ(ι x) on ι(X). The uniqueness part of the universal property for H then gives π ∘ ψ = φ.

## Why the hypothesis is needed
The Krull topology and the abstract definition of Q^ab say nothing on their own about which embedding problems over Q^ab can be solved. Proving projectivity unconditionally amounts to showing that Q^ab has cohomological dimension at most 1. That needs deep arithmetic input, such as the vanishing of Brauer groups of finite extensions of Q^ab from class field theory, and Mathlib has none of it. In the proof above, freeness is the only source of the lifts: the free generators can be sent anywhere, and the uniqueness clause turns agreement on generators into equality of homomorphisms.

```lean
/-- Projectivity of the absolute Galois group of `ℚ^ab`: every finite embedding problem
has a weak solution (a continuous lift through any surjection of finite groups). -/
def Result : Prop :=
  ∀ (H H' : Type) [Group H] [Finite H] [Group H'] [Finite H'] (π : H' →* H),
    Function.Surjective π →
    ∀ φ : GalQAb →* H, (∀ h : H, IsOpen ((φ : GalQAb → H) ⁻¹' {h})) →
      ∃ ψ : GalQAb →* H', (∀ h : H', IsOpen ((ψ : GalQAb → H') ⁻¹' {h})) ∧
        π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement of the Result matches the Lean `Result`: for every surjection of finite groups and every continuous homomorphism from G to the target, there is a continuous lift through the surjection. In other words, G is projective. The "field terms" paragraph is worded loosely, and the remark that this is equivalent to cd ≤ 1 adds something the Lean statement doesn't say. That remark is a standard fact, though (Serre, *Galois Cohomology* I, Props. 16 and 45), so it doesn't make the claim stronger than `Result`.
- **From wild: no.** The Result is a known theorem that holds unconditionally. The absolute Galois group of Q^ab is projective, and cd(Q^ab) ≤ 1, by Serre, *Galois Cohomology* Ch. II, Prop. 9. Every number field containing all roots of unity has cohomological dimension at most 1. So the conjecture isn't needed for this result.
  - The proof only uses the general fact that a free profinite group is projective. That is a textbook property of free groups and has nothing to do with the arithmetic of Q^ab.
  - The document's section "Why the hypothesis is needed" is misleading. It says proving projectivity unconditionally would need deep input. That input exists in the literature and is classical; Mathlib just doesn't have it. Lean being unable to prove something without the hypothesis doesn't make it new mathematics.
  - Encyclopedia of Mathematics calls exactly this statement the known weakening of Shafarevich's conjecture: "every finite embedding problem for G_{Q^ab} has a weak solution."
- **Novelty: known** (classical result, Serre). Search: "Q^ab cohomological dimension 1 projective absolute Galois group Serre".
- **Verdict:** not worth keeping. It is a known theorem derived from a stronger open conjecture, using only a generic property of free groups.

Sources:
- [Encyclopedia of Mathematics – Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
- [Harbater, notes on Shafarevich conjecture (sc1.pdf)](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Harbater, arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
- [Harbater, freegal.pdf](https://www2.math.upenn.edu/~harbater/freegal.pdf)
