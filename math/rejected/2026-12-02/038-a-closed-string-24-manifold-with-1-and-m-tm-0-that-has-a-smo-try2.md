# A closed string 24-manifold with Â = 1 and Â(M, TM) = 0 that has a smooth symmetry of prime order 71

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [038-a-closed-string-24-manifold-with-1-and-m-tm-0-that-has-a-smo-try2.lean](038-a-closed-string-24-manifold-with-1-and-m-tm-0-that-has-a-smo-try2.lean)

## Result
There is a closed 24-manifold M. Here closed means compact, Hausdorff and connected. M has these properties:
- it carries a string structure;
- it has a smooth injective map into some Euclidean space R^N and an oriented orthonormal frame for which the Chern-Weil A-hat genus is 1 and the A-hat genus twisted by the complexified tangent bundle is 0;
- it has a smooth self-map φ with φ^71 = id and φ ≠ id.

71 is prime, so φ is a diffeomorphism of exact order 71.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives:
   - the manifold M and its string structure;
   - the embedding data with Â = 1 and Â(M, TM) = 0;
   - a group G acting on M. G is finite and simple, and Nat.card G equals the Monster order. The action is faithful, and every g acts by a C^∞ map.
2. The last factor in the product that defines the Monster order is 71, so 71 divides |G|.
3. By Cauchy's theorem (Mathlib's `exists_prime_orderOf_dvd_card'`), G has an element g of order exactly 71.
4. Let φ(p) = g • p. By induction on n, the n-th iterate of φ is p ↦ gⁿ • p. Since g^71 = 1, this gives φ^71 = id.
5. φ is C^∞ because the hypothesis says every group element acts smoothly.
6. Suppose φ = id. Then g • p = 1 • p for every p, and faithfulness gives g = 1. The order of g would then be 1, not 71. So φ ≠ id.

## Why the hypothesis is needed
The conditions Â = 1 and Â(M, TM) = 0 pick out the manifolds of Hirzebruch's prize question. Nothing in general guarantees a symmetry on such a manifold, and Mathlib has no construction of any of them. The order-71 symmetry comes only from the hypothesized faithful smooth action of a group of Monster order, through Cauchy's theorem and faithfulness. The Result asks for this symmetry on the same manifold that meets the genus and string conditions, so the symmetry cannot be moved to some other space.

```lean
/-- A closed string 24-manifold with A-hat genus 1 and vanishing twisted A-hat genus
carrying a smooth self-map of exact period 71. -/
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
    ∃ φ : M → M, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      φ^[71] = id ∧ φ ≠ id
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim says the same thing as `Result`, and nothing more. In both, "closed" means compact, Hausdorff and connected. Both carry the same string condition, the same embedding-and-frame Chern–Weil data with Â = 1 and Â(M,TM) = 0, and a C^∞ map φ with φ^[71] = id and φ ≠ id. The English remark that φ is "a diffeomorphism of exact order 71" follows from 71 being prime and φ^71 = id, so it adds nothing beyond `Result`.
- **FROM_WILD: NO, because the hypothesis is only used as a special case.** The proof takes the hypothesized Monster action and keeps one cyclic subgroup. Cauchy's theorem applies because 71 divides the Monster's order, and faithfulness makes that subgroup act nontrivially. That is a one-line weakening: "Monster acts" becomes "Z/71 acts". It uses nothing particular to the Monster, its simplicity or moonshine. The step would go through unchanged for any group whose order is divisible by 71, and the order condition alone is enough. The Result is a special case of the hypothesis with a little group theory on top, which the criteria say should count as NO.
- **Weakness of the Result itself.** On its own, the Result asks whether some manifold in a Hirzebruch-type class (one known to be nonempty, by Mahowald–Hopkins) has a nontrivial smooth Z/71-action. It may well be reachable from known mathematics, for example by equivariant surgery or connected-sum constructions within string bordism. I did not settle this, but it makes the Result look weak, not deep. Even if it is open, it is not interesting evidence about the Monster.
- **Searches.** I searched for Hirzebruch's prize question with string manifolds and finite group actions. The existence part is settled by Mahowald–Hopkins (cited in the Han–Huang papers). A weak form was solved by rational surgery (Milivojević). The Monster-action part is still stated as open, and Ando–Hopkins–Rezk conjecture Monster actions in dimensions 24n. I found no paper that specifically constructs a Hirzebruch manifold with a Z/71 or other prime-order symmetry, so novelty is NOT FOUND. But the Result is a trivial weakening, so it is not worth keeping.

Sources:
- [Ando–Hopkins–Rezk orientation is surjective (arXiv 1911.10534)](https://arxiv.org/pdf/1911.10534)
- [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
- [Han–Huang, On characteristic numbers of 24 dimensional String manifolds (arXiv 2103.11413)](https://arxiv.org/pdf/2103.11413)
- [arXiv 2110.11022](https://arxiv.org/pdf/2110.11022.pdf)
- [NUS String24 notes](https://blog.nus.edu.sg/mathanf/files/2022/06/String24.pdf)
- [PJM v328 n2 p05](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-p.pdf)
