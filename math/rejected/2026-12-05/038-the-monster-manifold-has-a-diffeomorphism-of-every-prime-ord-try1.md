# The Monster manifold has a diffeomorphism of every prime order dividing |M|

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [038-the-monster-manifold-has-a-diffeomorphism-of-every-prime-ord-try1.lean](038-the-monster-manifold-has-a-diffeomorphism-of-every-prime-ord-try1.lean)

## Result
Assume the hypothesis. Then there is a connected closed smooth 24-dimensional string manifold M with these properties:
- For some smooth embedding in Euclidean space and some orientation, M has A-hat genus 1 and its A-hat genus twisted by the tangent bundle is 0.
- For each prime p that divides the order of the Monster (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71), M has a smooth self-map φ with φ^p = id and φ ≠ id. So φ is a diffeomorphism of prime order p.

For example, such a manifold would have a smooth symmetry of order 71.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives the manifold M with its string structure and genus data. It also gives a group G with `IsMonster G`, a faithful action of G on M, and smoothness of every map `x ↦ g • x`.
2. Take a prime p that divides `monsterOrder`. Since `Nat.card G = monsterOrder`, p also divides `|G|`.
3. G is finite, so Cauchy's theorem gives an element g ∈ G of order exactly p.
4. Set φ = `x ↦ g • x`. The hypothesis says φ is smooth.
5. By induction, applying φ n times is the map `x ↦ gⁿ • x`. Since `g^p = 1`, this gives `φ^[p] = id`.
6. Suppose φ = id. Then `g • x = 1 • x` for every x, and faithfulness forces g = 1. Then g has order 1, but its order is the prime p > 1. This contradiction shows φ ≠ id.

## Why the hypothesis is needed
Getting diffeomorphisms of all fifteen prime orders needs a finite group of order exactly `monsterOrder` that acts faithfully and smoothly. The hypothesis is the only source of such an action. Without it, nothing in Mathlib even produces a group of that order that is also simple (`IsSimpleGroup`).

The same M must also have A-hat genus 1, twisted A-hat genus 0 and a string structure. So the order-p symmetries cannot come from a simpler stand-in such as a torus, which fails the genus condition.

```lean
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∀ p : ℕ, p.Prime → p ∣ monsterOrder →
      ∃ φ : M → M, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
        φ^[p] = id ∧ φ ≠ id
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **Verdict: not worth keeping.** The Result is just the Hypothesis with most of its content removed.

**Match.** The English says what `Result` says. The phrase "smooth embedding" looks stronger than the Lean, which only asks for a smooth injective `f`. But `IsOrientedFrame` needs 24 orthonormal vectors in the image of `mfderiv f` at every point, so `f` is an immersion. An injective immersion of a compact manifold is an embedding, so the wording is accurate. The step from `φ^[p] = id` to "diffeomorphism of order p" also holds. φ is invertible with smooth inverse φ^[p−1]. Since φ ≠ id and p is prime, its order is exactly p.

**From the wild part.** No. The proof only does this:
- It takes the Monster action from the hypothesis.
- It uses Cauchy's theorem to get an element of each prime order dividing |M|.
- It uses faithfulness to show that element acts nontrivially.

That makes the Result a direct weakening of the hypothesis, the cyclic subgroups of prime order instead of the whole Monster. The simplicity of the group, the full group order and the moonshine motivation are never used. The "Why the hypothesis is needed" section only argues that no other source of such maps is available. That is not evidence that the Result depends on the speculative part in any interesting way.

The weakened question, whether a Hirzebruch manifold has a diffeomorphism of order p for each of the 15 primes, isn't obviously trivial. A circle action would give every order at once, but it is ruled out: by Atiyah–Hirzebruch, a spin manifold with a nontrivial circle action has Â = 0. Still, this formalization says nothing about that question beyond what the full Monster hypothesis already gives.

**Possible fatal problem.** A recent arXiv preprint, Gettig, "On p-Group Actions and Index Divisibilities" (arXiv:2611.28449), claims that no closed connected 24-dimensional spin manifold with Â = 1 and Â(M; T_ℂM) = 0 has a smooth nontrivial Monster action. I have not verified it and it does not appear to be peer-reviewed. Its main divisibility theorem needs dim ≤ 2(p−1), so in dimension 24 it only applies for p ≥ 13. The abstract also mentions actions "with no stationary points". If the preprint is right, the Hypothesis is false and this implication is vacuous. The abstract alone doesn't say whether the argument also rules out a single order-13 to order-71 symmetry with fixed points. If it does, it would make the Result false outright.

**Novelty.** I found no paper stating the Result as written. The deduction itself is a textbook use of Cauchy's theorem. Older papers (2019, 2021, 2024) list the Monster action as open.

Searches: one web search on Hirzebruch's prize question, prime-order actions and the Monster, and the abstract page of arXiv:2611.28449. I read only the abstract, not the full paper.

Sources:
- [Gettig, On p-Group Actions and Index Divisibilities (arXiv:2611.28449)](https://arxiv.org/pdf/2611.28449)
- [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
- [Devalapurkar, The Ando-Hopkins-Rezk orientation is surjective (arXiv:1911.10534)](https://arxiv.org/pdf/1911.10534)
- [On characteristic numbers of 24 dimensional String manifolds (arXiv:2103.11413)](https://arxiv.org/pdf/2103.11413)
- [Pacific J. Math 328(2), 2024](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-p.pdf)
- [Mod 3 Congruence and Twisted Signature of 24 Dimensional String Manifolds (arXiv:1211.6949)](https://arxiv.org/pdf/1211.6949)
