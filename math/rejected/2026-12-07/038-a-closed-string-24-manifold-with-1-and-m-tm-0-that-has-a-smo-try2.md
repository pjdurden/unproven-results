# A closed string 24-manifold with Â = 1 and Â(M,TM) = 0 that has a smooth diffeomorphism of exact prime period p for each of the fifteen Monster primes

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [038-a-closed-string-24-manifold-with-1-and-m-tm-0-that-has-a-smo-try2.lean](038-a-closed-string-24-manifold-with-1-and-m-tm-0-that-has-a-smo-try2.lean)

## Result
There is a connected, closed, smooth 24-dimensional string manifold M with three properties:
- Its A-hat genus is 1.
- Its A-hat genus twisted by the tangent bundle is 0. Both genera are computed by Chern-Weil forms from an embedding in Euclidean space and an orientation.
- For each prime p in {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}, M has a smooth self-map φ with exact period p. That means φ^p = id and φ^k ≠ id for 0 < k < p.

So M carries smooth actions of the cyclic groups Z/2, Z/3, ..., Z/59, Z/71, and each action is effective. In particular, a Hirzebruch-type manifold (Â = 1, Â(M,TM) = 0) would have a smooth effective symmetry of order 71.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives M with all its manifold, string and genus data, a group G with `IsMonster G`, a faithful action of G on M, and the fact that every map `p ↦ g • p` is smooth. The manifold and genus data carry over unchanged.
2. Each p in the list is prime and divides `monsterOrder`. This is checked by `norm_num` on numerals.
3. G is finite and `Nat.card G = monsterOrder`. Cauchy's theorem (`exists_prime_orderOf_dvd_card`) then gives an element g ∈ G with `orderOf g = p`.
4. Take φ = (x ↦ g • x). Smoothness is part of the hypothesis.
5. By induction on k, the k-th iterate of φ is x ↦ g^k • x. Since g^p = 1, we get φ^p = id.
6. Suppose φ^k = id for some 0 < k < p. Then g^k • x = 1 • x for every x. Faithfulness of the action gives g^k = 1, so p = orderOf g divides k. That forces p ≤ k, which contradicts k < p.

## Why the hypothesis is needed
The Result asks for a single manifold that has all of the following at once:
- the string condition,
- Â = 1,
- Â(M,TM) = 0,
- effective smooth cyclic symmetries of the large prime orders 47, 59 and 71.

Manifolds with the genus conditions are known to exist. What is not known is whether any of them admits such symmetries. Large cyclic symmetry and Â genus constrain each other: circle actions force Â = 0 on spin manifolds, and prime-order actions give fixed-point congruences for Â. There is also no easy construction. For example, permuting copies in a Z/p-symmetric connected sum changes Â by multiples of p, so it cannot reach Â = 1 starting from S^24.

In the proof, the Monster action supplies the symmetries, and the manifold half of the hypothesis supplies the genus and string data. Without the wild claim, nothing provides both on the same space.

```lean
/-- The fifteen primes dividing the order of the Monster. -/
def monsterPrimes : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

/-- A closed connected string 24-manifold with A-hat genus 1 and vanishing twisted A-hat genus
carries, for each Monster prime `p`, a smooth self-map of exact period `p`. -/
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
    ∀ p ∈ monsterPrimes, ∃ φ : M → M,
      ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      φ^[p] = id ∧ ∀ k : ℕ, 0 < k → k < p → φ^[k] ≠ id
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Match.** The English text says what Result says. Because φ^[p] = id, φ is automatically a diffeomorphism with smooth inverse φ^[p−1], so calling it a "diffeomorphism" is accurate. "Exact period p" and "effective Z/p action" agree with the Lean condition (φ^[k] ≠ id for 0 < k < p). The manifold, string and genus parts are copied word for word from the Hypothesis.

**From wild: rejected.**
- **It is a trivial weakening.** The Result just forgets the Monster. It keeps one cyclic subgroup of prime order for each of the 15 primes, which Cauchy's theorem supplies, and uses faithfulness to get exact period. None of the Monster's structure matters: simplicity, the specific order, how the subgroups fit together. Any finite group whose order has these prime divisors, acting faithfully and smoothly, would give the same conclusion. That is the "decorative / special case" situation.
- **The open question is the Monster action, not this weaker statement.** The Result asks for separate Z/p actions, possibly a different one for each p, all on one Hirzebruch manifold. Nobody has shown this is hard. Plausible routes have not been ruled out, e.g. equivariant connected sums along fixed points of seed string manifolds with Z/p actions where Â is nonzero mod p, plus rational or equivariant surgery in the style of Milivojević. The note's "why needed" section rules out only the naive free-orbit construction. That is not evidence of difficulty, and since I'm unsure, the instructions say to answer NO.
- **The Hypothesis may also be false.** Gettig's preprint arXiv:2611.28449 ("On p-Group Actions and Index Divisibilities") says it shows that no such manifold has a nontrivial smooth Monster action, answering Hirzebruch's question in the negative. I have not checked it and it is not refereed. If it holds, the Hypothesis is refuted, and Result can only be true for reasons unrelated to it. The preprint's mod-p theorem covers actions without stationary points in dimension n ≤ 2(p−1), i.e. p ≥ 13 when n = 24. It does not obviously rule out Z/p actions that have fixed points, so it neither proves nor disproves Result.

**Novelty.** Searches found:
- Hirzebruch's prize question in its weak form (existence, solved by Hopkins–Mahowald; Milivojević gave a rational-surgery construction) and its strong form (Monster action, open).
- Devalapurkar's AHR-surjectivity paper, which mentions the Monster conjecture.
- The Gettig preprint above.

None of them states or rules out the per-prime Z/p version. Verdict: not worth keeping. It is a mechanical corollary of a hypothesis that may well be false, and its own status is just "unknown", not "hard".

Sources:
- [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
- [Devalapurkar, The Ando-Hopkins-Rezk orientation is surjective (arXiv:1911.10534)](https://arxiv.org/pdf/1911.10534)
- [Gettig, On p-Group Actions and Index Divisibilities (arXiv:2611.28449)](https://arxiv.org/abs/2611.28449)
- [Mod 3 Congruence and Twisted Signature of 24 Dimensional String Manifolds (arXiv:1211.6949)](https://arxiv.org/pdf/1211.6949)
