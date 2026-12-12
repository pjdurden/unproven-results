# Under Shafarevich's conjecture, G(Q^ab) either counts homomorphisms like a free group of rank n or properly solves every finite embedding problem

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [031-under-shafarevich-s-conjecture-g-q-ab-either-counts-homomorp-try2.lean](031-under-shafarevich-s-conjecture-g-q-ab-either-counts-homomorp-try2.lean)

## Result
Write G = Gal(Q̄/Q^ab) with its Krull topology. Assuming the hypothesis, one of these two holds:

1. **Finite rank:** there is a natural number n such that for every finite group H, the number of continuous homomorphisms G → H is exactly |H|^n.
2. **Proper solvability:** every finite embedding problem for G has a proper solution. That is, for every surjection π : A → B of finite groups and every continuous surjection φ : G → B, there is a continuous surjection ψ : G → A with π ∘ ψ = φ.

The second branch is strictly stronger than the weak (not necessarily surjective) lifting property. That weaker property is already known unconditionally from cd(G) ≤ 1.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives a set X, a map ι : X → G that converges to 1, and the universal property: finitely supported maps X → H extend to unique continuous homomorphisms G → H.
2. **Case X finite.** Restricting along ι gives a bijection from continuous homomorphisms G → H to the maps X → H. Existence in the universal property gives surjectivity. Uniqueness gives injectivity. So the count is |H|^|X|, and we take n = |X|.
3. **Case X infinite.** Let f = φ ∘ ι. Its support S lies inside {x : ι x ∉ ker φ}. Since ker φ is open, S is finite.
4. Since X is infinite and S is finite, the complement of S is infinite. So there is an injection e from the finite group ker π into X \ S.
5. Define g : X → A as follows. On e(k), set g = k. Elsewhere set g = s(f x), where s is a section of π with s(1) = 1. Then g has finite support (inside S ∪ range e), and π ∘ g = f.
6. Let ψ be the continuous extension of g. Both π ∘ ψ and φ are continuous and extend f, so uniqueness gives π ∘ ψ = φ.
7. ψ is surjective. Take any a in A. Pick y with φ(y) = π(a). Then k = ψ(y)⁻¹a lies in ker π, and ψ(y · ι(e k)) = ψ(y) · k = a.

## Why the hypothesis is needed
Without the hypothesis, the only known fact in this direction is the weak lifting property (from cd ≤ 1). The previous submission covered only that and was rejected.

Outside Mathlib, it is a known fact that G is not finitely generated. That rules out branch 1 (n = 0 is excluded too, since Q^ab is not algebraically closed). So the Result really says that G properly solves every finite embedding problem. For the countably generated group G, Iwasawa's criterion says this is equivalent to G being free of countable rank, which is the open conjecture itself. So the Result cannot be proved unconditionally without settling the conjecture.

The proof also does more than restate the definition. Surjectivity in branch 2 comes from spending infinitely many free generators on the kernel, which is something projectivity alone cannot supply.

```lean
/-- Continuous homomorphisms from `G` to a discrete group `H`. -/
abbrev ContHom (G : Type) [Group G] [TopologicalSpace G] (H : Type) [Group H] : Type :=
  {φ : G →* H // ∀ h : H, IsOpen ((φ : G → H) ⁻¹' {h})}

/-- Either `G_{ℚ^ab}` counts homomorphisms into finite groups like a free group of finite rank,
or every finite embedding problem for `G_{ℚ^ab}` has a proper (surjective) solution. -/
def Result : Prop :=
  (∃ n : ℕ, ∀ (H : Type) [Group H] [Finite H],
      Nat.card (ContHom GalQAb H) = Nat.card H ^ n) ∨
  (∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (π : A →* B),
    Function.Surjective π →
    ∀ φ : GalQAb →* B, (∀ b : B, IsOpen ((φ : GalQAb → B) ⁻¹' {b})) →
      Function.Surjective φ →
      ∃ ψ : GalQAb →* A, (∀ a : A, IsOpen ((ψ : GalQAb → A) ⁻¹' {a})) ∧
        Function.Surjective ψ ∧ π.comp ψ = φ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean Result. Branch 1 says the number of continuous homomorphisms into every finite H is |H|^n. Branch 2 says every finite embedding problem has a continuous surjective solution. The extra commentary ("G is not finitely generated", "Iwasawa equivalence") is not part of the formal claim, but it doesn't overstate it.
- **From wild: NO.** The Result is a restatement, not a consequence:
  - Free profinite groups of infinite rank are ω-free: every finite embedding problem has a proper solution. This is a textbook fact (Fried–Jarden, *Field Arithmetic*, ch. 17 and 25). Branch 1 is just the finite-rank case of the universal property.
  - The submission itself says that G(Q^ab) is known to be countably generated and not finitely generated. With those known facts, branch 1 is ruled out, and Iwasawa's criterion makes branch 2 equivalent to G being free of countable rank, which is the hypothesis.
  - So, given known mathematics, Hypothesis ⇔ Result. The proof just unpacks the definition plus the standard argument that spare generators can be sent to the kernel. "Spending infinitely many free generators on the kernel" is exactly the classical proof that free groups of infinite rank are ω-free. Nothing new comes from the hypothesis; the Result is the conjecture in Iwasawa form.
  - It is also no stronger than the "If true" line already listed (every finite group is a Galois group over Q^ab). It is the standard equivalent reformulation.
- **Novelty: KNOWN.** Iwasawa's criterion is classical (Iwasawa 1953; Fried–Jarden), and so is "free of infinite rank ⇒ every finite embedding problem is properly solvable." The fact that the Shafarevich conjecture is equivalent to ω-freeness of Q^ab is also standard; it is the usual framing, as in the Fried–Völklein and Harbater literature.
- **Verdict:** Not worth keeping. It is a known equivalent reformulation of the hypothesis.

Sources:
- [Embedding problem (Wikipedia)](https://en.wikipedia.org/wiki/Embedding_problem)
- [Jarden, free profinite groups of uncountable rank](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
- [Bary-Soroker–Haran–Harbater, semi-free groups](https://www2.math.upenn.edu/~harbater/semifree.pdf)
- [arXiv math/0610093](https://www.arxiv.org/pdf/math/0610093)
- [Harbater, AOF](https://www2.math.upenn.edu/~harbater/AOF.pdf)
