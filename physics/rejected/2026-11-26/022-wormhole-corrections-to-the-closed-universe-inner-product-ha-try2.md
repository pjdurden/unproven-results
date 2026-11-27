# Wormhole corrections to the closed-universe inner product have unbounded rank

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [022-wormhole-corrections-to-the-closed-universe-inner-product-ha-try2.lean](022-wormhole-corrections-to-the-closed-universe-inner-product-ha-try2.lean)

## Result
Take any family of k closed-universe preparations that the semiclassical inner product treats as linearly independent. The wormhole correction to their Gram matrix, G − pert, has rank at least k − 1. The semiclassical theory has independent families of every size, so the correction has unbounded rank. This means the gap between the perturbative and nonperturbative inner products cannot be a finite-rank effect. Suppose the correction were a sum of finitely many factorized terms, as it would be with a finite number of wormhole channels. Then the Hilbert space would still be finite-dimensional, but it could never be one-dimensional.

## How it follows from the hypothesis
1. A positive definite k×k Gram matrix is invertible, so its rank is exactly k (`posDef_rank`).
2. Matrix rank is subadditive under subtraction: rank(A − B) ≤ rank A + rank B. This holds because the range of A − B lies in the sum of the two ranges (`rank_sub_le'`).
3. The perturbative Gram matrix equals G_f − (G_f − pert_f), where G_f − pert_f is the wormhole correction. By steps 1 and 2, k ≤ rank G_f + rank(correction).
4. Part (ii) of the hypothesis gives rank G_f ≤ 1, so k ≤ rank(correction) + 1.
5. The field `pert_indep` gives, for every n, an injective family of n + 1 preparations that is perturbatively independent. By step 4, the correction on that family has rank at least n.

## Why the hypothesis is needed
Take a world where the semiclassical inner product is the Kronecker delta. Nonperturbatively, states 0 and 1 survive and state 2 becomes null, so the nonperturbative Hilbert space is two-dimensional. On the preparations (0, 1, 2), the perturbative Gram matrix is the 3×3 identity, which is positive definite. The correction is diag(0, 0, −1), which has rank 1, so the bound 3 ≤ 1 + 1 fails. The bound needs the collapse all the way to one dimension, not just some reduction. If the nonperturbative space has dimension r, the same argument only gives rank at least k − r.

```lean
open scoped ComplexOrder
open scoped Matrix

/-- The wormhole (nonperturbative minus perturbative) correction to the Gram matrix
  of a finite family of closed-universe preparations. -/
def wormholeCorrection (w : World) {k : ℕ} (f : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  prepGram w.G f - prepGram w.pert f

/-- On every perturbatively independent family of k preparations, the wormhole correction
  has rank at least k - 1; consequently it has unbounded rank on injective families. -/
def Result (w : World) : Prop :=
  (∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.pert f).PosDef →
      k ≤ (wormholeCorrection w f).rank + 1) ∧
  (∀ n : ℕ, ∃ (k : ℕ) (f : Fin k → ℕ), Function.Injective f ∧
      n ≤ (wormholeCorrection w f).rank)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH: NO.** The "Result" section and steps 1–5 match the Lean `Result` exactly: on a perturbatively positive-definite family of k preparations, rank(G_f − pert_f) ≥ k − 1, and the rank is unbounded on injective families. The prose then claims two things the Lean does not:
- "The gap … cannot be a finite-rank effect" is fair as a paraphrase of unbounded rank. But the Lean only bounds the rank of each finite family's correction matrix. It says nothing about the correction as an operator or as a kernel.
- "Suppose the correction were a sum of finitely many factorized terms … Then the Hilbert space would still be finite-dimensional, but it could never be one-dimensional." This is not in `Result`, and its first half is wrong. Assume the correction has rank ≤ r everywhere and the perturbative inner product has independent families of every size. Then rank G_f ≥ k − r for every k, so the nonperturbative Hilbert space is infinite-dimensional, not finite-dimensional. The English therefore claims more than `Result`, and part of that extra claim is false.

**2. FROM_WILD: NO.** The hypothesis is genuinely used: the stated counterexample shows the bound fails at dimension 2. But the use is one line of linear algebra. Write pert_f = G_f − C_f. Then k = rank(pert_f) ≤ rank(G_f) + rank(C_f) ≤ 1 + rank(C_f). That is the hypothesis's "rank ≤ 1" in another form, and the step that gives unboundedness is just the modelling field `pert_indep`. It adds no physics: "the true Gram matrix has rank 1 and the semiclassical one is full rank, so their difference has large rank" is a restatement or immediate corollary of the hypothesis. Parts (i) and (iii) of the hypothesis (nonzero, and *real*) are never used, so the one striking feature of HUZ, reality, plays no role. The modelling is also thin. `World` imposes no relation between G and pert, such as wormhole terms being O(e^{-S₀})-suppressed entry by entry. A result that combined that smallness with the large rank would have been interesting. This one does not.

**3. NOVELTY: NOT FOUND as a stated lemma, but the content is folklore.** The literature already says that perturbatively independent closed-universe states, linearly independent in the perturbative Hilbert space, span the same one-dimensional space nonperturbatively. It also says all naive inner products get large wormhole corrections and the Gram matrix has rank one. The "rank ≥ k − 1" bound is one triangle inequality away from those statements. I ran two web searches on HUZ, wormhole corrections, rank and "finite rank". Neither found the bound written out explicitly. Sources:
- [Harlow–Usatyuk–Zhao arXiv:2501.02359](https://arxiv.org/html/2501.02359v2), and the [JHEP version](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Usatyuk–Wang–Zhao, Closed universes in 2D gravity, arXiv:2402.00098](https://arxiv.org/pdf/2402.00098)
- [The gravitational path integral from an observer's point of view, arXiv:2501.02632](https://arxiv.org/pdf/2501.02632): perturbatively independent sets span the same space nonperturbatively
- [Nomura et al., arXiv:2505.20390](https://arxiv.org/html/2505.20390v2)
- [JHEP10(2025)166](https://link.springer.com/article/10.1007/JHEP10(2025)166)
- [arXiv:2602.02682](https://arxiv.org/html/2602.02682v1)
- [arXiv:2606.04575](https://arxiv.org/html/2606.04575v1)
- [AlphaXiv overview of 2501.02359](https://alphaxiv.org/overview/2501.02359v2): Gram matrix has rank one

**Verdict:** not worth keeping. It is a trivial corollary of the hypothesis, and the English adds an incorrect claim about finite-rank corrections.
