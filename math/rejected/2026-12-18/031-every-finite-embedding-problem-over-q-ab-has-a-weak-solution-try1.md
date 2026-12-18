# Every finite embedding problem over Q^ab has a weak solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [031-every-finite-embedding-problem-over-q-ab-has-a-weak-solution-try1.lean](031-every-finite-embedding-problem-over-q-ab-has-a-weak-solution-try1.lean)

## Result
Take finite groups A and B, a surjective homomorphism α : B → A, and a continuous homomorphism φ from the absolute Galois group of Q^ab onto... into A. Then there is a continuous homomorphism ψ from the absolute Galois group of Q^ab into B with α ∘ ψ = φ.

In Galois terms: suppose L/Q^ab is a finite Galois extension whose group is a quotient of B through α. Then L can be enlarged, compatibly with α, to an extension cut out by a homomorphism into B. In other words, the absolute Galois group of Q^ab is a projective profinite group. This is the group-theoretic form of the statement that Q^ab has cohomological dimension at most 1.

## How it follows from the hypothesis
Suppose the group is free profinite on ι : X → G.
1. The kernel of φ is φ⁻¹{1}. That set is open, so the kernel is an open subgroup. By the convergence condition, ι x lies outside the kernel for only finitely many x.
2. Pick a set-theoretic section s : A → B of α with s(1) = 1. This uses surjectivity, with 1 sent to 1 by hand.
3. Set f(x) = s(φ(ι x)). Then f(x) = 1 whenever ι x is in the kernel, so f is 1 for almost all x. The universal property then gives a continuous homomorphism ψ : G → B with ψ(ι x) = f(x).
4. α ∘ ψ is continuous, because the preimage of a point is a union of the open fibres of ψ. It also sends ι x to α(s(φ(ι x))) = φ(ι x).
5. φ also sends ι x to φ(ι x), and φ(ι x) = 1 for almost all x by step 1. The uniqueness part of the universal property, applied with target A, therefore forces α ∘ ψ = φ.

## Why the hypothesis is needed
Projectivity of the absolute Galois group of Q^ab is a deep arithmetic fact. Proving it without the hypothesis needs class field theory, for example vanishing of Brauer groups along the cyclotomic tower, and none of that is in Mathlib. From the freeness hypothesis it follows by the lifting argument above: the existence part of freeness builds the lift, and the uniqueness part shows that it really lifts φ.

```lean
/-- Every finite embedding problem for the absolute Galois group of `ℚ^ab` is weakly
solvable: continuous maps to `A` lift through any surjection `B → A` of finite groups. -/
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
- **Match:** `Result` says that every finite embedding problem for G = Gal(Q̄/Q^ab) has a weak solution: continuous maps to A lift through any surjection B → A, with continuity given by open fibres. For profinite groups, that is the definition of being projective, which is the same as cd ≤ 1. The English says exactly this and claims nothing extra. Its remark that "proving it without the hypothesis needs class field theory, none in Mathlib" is commentary, not part of the claim.
- **From the wild part:** No. That G_{Q^ab} is projective, i.e. cd(Q^ab) ≤ 1, is a classical theorem. Serre's *Galois Cohomology* (II.3.3) shows that a number field's extension containing the cyclotomic Ẑ-extension, or all roots of unity, has cohomological dimension ≤ 1. The proof uses Br(K) = 0 for such fields together with the Merkurjev–Suslin argument. So the hypothesis is not needed. On top of that, "free profinite ⇒ projective" is a textbook fact (Fried–Jarden, *Field Arithmetic*, Ch. 22). The derivation is just the lifting property of free profinite groups. It uses no arithmetic content and does not touch the open part of the conjecture, which is that G is actually free rather than only projective. Once the hypothesis is assumed, the Result is a weakening of it whose conclusion is already known to be true. That matters because the real content of Shafarevich's conjecture sits exactly in the gap between projective and free. In ω-free / Iwasawa terms, the open question is whether every embedding problem is *properly* solvable. The Result only asks for *weak* solvability. The fact that Mathlib can't yet formalize the cd ≤ 1 proof doesn't make the statement new.
- **Novelty:** My web search found the [Encyclopedia of Mathematics entry on the Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture). It states that projectivity is equivalent to cd ≤ 1 and that this holds for G_{Q^ab}, though it gives no proof. The same entry presents "free profinite of countable rank" as established. I haven't checked that against a primary source, and it doesn't change these verdicts. Background I used: [Cohomological dimension (Wikipedia)](https://Www.wikipedia.org/wiki/Cohomological_dimension), and [Labute–Lemire–Mináč–Swallow](https://arxiv.org/abs/math/0411446v2), which cites Serre for cd-1 facts. The search did not turn up the Serre II.3.3 citation itself; I gave it from memory.
- **Verdict:** Not worth keeping. It is a weakening of the hypothesis to a statement already known to be true.

Sources:
- [Encyclopedia of Mathematics ,  Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
- [Cohomological dimension (Wikipedia)](https://Www.wikipedia.org/wiki/Cohomological_dimension)
- [arXiv math/0411446](https://arxiv.org/abs/math/0411446v2)
