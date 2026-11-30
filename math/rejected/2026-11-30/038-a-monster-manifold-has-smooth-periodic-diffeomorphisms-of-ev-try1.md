# A Monster manifold has smooth periodic diffeomorphisms of every prime order dividing |M|

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [038-a-monster-manifold-has-smooth-periodic-diffeomorphisms-of-ev-try1.lean](038-a-monster-manifold-has-smooth-periodic-diffeomorphisms-of-ev-try1.lean)

## Result
There is a closed (compact, Hausdorff), connected, smooth 24-dimensional string manifold M with these properties:
- With some smooth embedding into Euclidean space and some oriented frame, its A-hat genus is 1 and its A-hat genus twisted by TM vanishes.
- For every prime p dividing the order of the Monster (p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71), M has a smooth self-map φ that satisfies φ^p = id and φ ≠ id. Since p is prime, φ is a diffeomorphism of order exactly p.

In particular, this Hirzebruch-type manifold would carry a smooth symmetry of order 71, one of order 59, one of order 47, and so on.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives M with its smooth structure, the string condition, the genus data, and a finite group G with a faithful action by smooth maps, where Nat.card G equals the Monster order.
2. Fix a prime p dividing the Monster order. Give G a Fintype structure. Then p divides Fintype.card G.
3. By Cauchy's theorem (`exists_prime_orderOf_dvd_card`), there is g in G with orderOf g = p.
4. Let φ be x ↦ g • x. It is smooth because the hypothesis says each g acts by a smooth map.
5. By induction on n, φ^[n] x = gⁿ • x. So φ^[p] x = g^(orderOf g) • x = 1 • x = x, which means φ^p = id.
6. Suppose φ = id. Then g • a = 1 • a for every a, and faithfulness forces g = 1. That would make orderOf g = 1, which contradicts p > 1. So φ ≠ id.

## Why the hypothesis is needed
The result asks for one manifold that is a closed string manifold, has the stated A-hat genus data in this formal setting, and also has smooth symmetries of all fifteen prime orders, including 71, 59 and 47. Nothing in Mathlib builds a 24-manifold with these genus properties, let alone one with such periodic symmetries. Here both come from the hypothesis. The large prime-order symmetries are forced by the Monster action through Cauchy's theorem and faithfulness. Without the Monster acting, there is no reason a manifold with these characteristic numbers should have a smooth symmetry of order 71.

```lean
/-- A closed connected smooth string 24-manifold with A-hat genus 1 and vanishing twisted
A-hat genus, carrying, for every prime `p` dividing the Monster order, a smooth self-map of
exact order `p`. -/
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
      ∃ φ : M → M, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ φ^[p] = id ∧ φ ≠ id
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English Result section says the same thing as the Lean `Result`. The Lean version asks for a closed, connected, smooth, string 24-manifold with Â = 1 and Â(M, TM) = 0, computed from an injective smooth map `f` and an oriented frame `v`. For each prime p dividing |M| it asks for a smooth φ with φ^[p] = id and φ ≠ id. The English calls `f` an "embedding" though Lean only asks for an injective smooth map. That is harmless: `IsOrientedFrame` makes the pushed frame orthonormal, so `f` is an immersion, and an injective immersion from a compact space is an embedding. "Order exactly p" follows because p is prime. The heading "A Monster manifold has…" reads like a conditional, but the Result text itself states the existence claim correctly.
- **From the wild part.** No. The Result is a direct weakening of the Hypothesis. Unpack the Hypothesis, apply Cauchy's theorem to G, act by the element g of order p, and use faithfulness to get φ ≠ id. The Monster is used only through its order, and that step is textbook group theory. Every other part of the Result (string structure, genus data) is copied from the Hypothesis unchanged. So the Result is a special case of the Hypothesis with one standard lemma added, which by the rules means NO. One thing could be interesting on its own: showing that some Hirzebruch manifold carries smooth Z/71, Z/59 or Z/47 actions without assuming the Monster. Even that is not much, because the actions are not required to fit together or to be compatible with anything. Free Z/p actions are ruled out anyway, since the quotient would be a string manifold with Â = 1/p, which is not an integer. The derivation here adds nothing beyond the Hypothesis. Not worth keeping.
- **Novelty.** I found no paper claiming smooth prime-order actions for all primes dividing |M| on a manifold of this kind. Every source I found says the Monster part of Hirzebruch's question is still open. Mahowald–Hopkins proved that the manifold exists, and Milivojević gave a rational-surgery construction. Devalapurkar's paper on the Ando–Hopkins–Rezk orientation conjectures Monster actions in dimensions 24n. Search used: "Hirzebruch prize question 24-dimensional string manifold Monster action finite group actions prime order Witten genus".

Sources:
- [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
- [The Ando–Hopkins–Rezk orientation is surjective (arXiv 1911.10534)](https://arxiv.org/pdf/1911.10534)
- [On characteristic numbers of 24 dimensional String manifolds (arXiv 2103.11413)](https://arxiv.org/pdf/2103.11413)
- [NUS copy of String24](https://blog.nus.edu.sg/mathanf/files/2022/06/String24.pdf)
- [Mod 3 congruence and twisted signature of 24-dimensional string manifolds (arXiv 1211.6949)](https://arxiv.org/pdf/1211.6949)
