# In a one-state closed universe, the wormhole correction to the semiclassical inner product has unbounded rank

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [022-in-a-one-state-closed-universe-the-wormhole-correction-to-th-try2.lean](022-in-a-one-state-closed-universe-the-wormhole-correction-to-th-try2.lean)

## Result
Let `C = pert − G` be the correction that the full gravitational path integral, wormholes included, makes to the semiclassical inner product of prepared closed-universe states. Under the hypothesis, `C` cannot be a finite-rank correction. For every `n` there is a finite family of distinct preparations on which the Gram matrix of `C` has rank at least `n`. More precisely, on any family of `n+1` preparations that are independent in the semiclassical sense, `C` has rank at least `n`.

This means a few "wormhole modes" cannot carry the step from the perturbative to the nonperturbative Hilbert space. That step must change the inner product in arbitrarily many independent directions at once. One would naively expect the opposite: a small, low-rank nonperturbative correction.

## How it follows from the hypothesis
1. Fix `n`. The perturbative-independence axiom `pert_indep (n+1)` gives `n+1` distinct preparations `f` whose perturbative Gram matrix is positive definite.
2. A positive definite matrix is invertible, so its rank is `n+1` (lemma `posDef_rank`).
3. On `f`, the perturbative Gram matrix splits into the correction Gram matrix plus the nonperturbative one: `prepGram pert f = prepGram C f + prepGram G f` (`hsplit`).
4. Matrix rank is subadditive (`rank_add_le'`, proved through ranges of `mulVecLin` and `finrank` of a sup of submodules). So `n+1 ≤ rank(prepGram C f) + rank(prepGram G f)`.
5. Part (ii) of the hypothesis gives `rank(prepGram G f) ≤ 1`, so `rank(prepGram C f) ≥ n`.

## Why the hypothesis is needed
Take the world `wδ` where the path integral adds nothing: `G = pert = δ`, the Kronecker inner product. It satisfies every axiom. The lemma `deltaK_gram` proves that `δ` is positive semidefinite on any family, repetitions allowed, by writing its Gram matrix as `M Mᴴ`, where `M` is the 0/1 incidence matrix of the labels. In this world the correction is identically zero, so its rank is 0 on every family and `Result` fails at `n = 1`. More generally, if the axioms hold and `G` has Gram rank at most 1 on every family (part (ii) of the hypothesis), `Result` holds. So any world where `Result` fails must have Gram matrices of `G` with rank 2 or more. The hypothesis's rank-one collapse is what makes the correction unbounded.

```lean
/-- The nonperturbative (wormhole) correction to the semiclassical inner product. -/
def corr (w : World) : ℕ → ℕ → ℂ := fun a b => w.pert a b - w.G a b

/-- The wormhole correction is not of finite rank: for every `n` some family of
  distinct preparations sees a correction of rank at least `n`. -/
def Result (w : World) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (f : Fin k → ℕ), Function.Injective f ∧
    n ≤ (prepGram (corr w) f).rank
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The main English sentence is a fair reading of `Result`: for every `n` there is an injective family on which `rank(prepGram (pert − G) f) ≥ n`. The "More precisely" sentence goes further. It says *any* family of `n+1` semiclassically independent preparations gives rank ≥ `n`. `Result` only says *some* family exists. The proof would support the stronger claim, but `Result` does not state it, so the English claims more than the Lean. The physics glosses ("a few wormhole modes cannot carry the step", "one would naively expect a small low-rank correction") are not formalized either. Following the "if unsure, NO" rule, I answer NO.

**2. FROM_WILD.** The proof is basic linear algebra: a full-rank matrix minus a matrix of rank ≤ 1 has rank at least the full rank minus 1. Only part (ii), rank ≤ 1, is used, and only as some finite rank bound. Two problems follow:
- Parts (i) and (iii), which are what make the hypothesis wild (a nonzero, *real*, one-state space), are never used.
- Swapping "rank ≤ 1" for any finite rank bound R still gives the same conclusion, with n − R + 1. So the result really comes from "finite-dimensional nonperturbative Hilbert space vs. infinite-dimensional perturbative one". That holds in any model with finite entropy, for example the black-hole interior non-isometric codes.

The other source of strength is the modelling axiom `pert_indep`, which builds in infinite perturbative rank. The result just says infinite rank minus finite rank is still infinite. Physically, `corr = pert − G` is also not a natural object. In the GPI, G is not "perturbative + small correction". Wormhole contributions are O(1) or larger. Usatyuk–Wang–Zhao already say that naive observables get large wormhole corrections, so the "naive expectation" this claims to overturn is not one anyone in the field holds. The hypothesis is only used in a weak, decorative way.

**3. NOVELTY.** Searched for: closed universe one-dimensional Hilbert space, wormhole corrections, null states, perturbative inner product (Usatyuk/Wang/Zhao/Harlow). The contrast is already in the literature:
- Usatyuk–Wang–Zhao: perturbatively the Hilbert space is rich, nonperturbatively it is one-dimensional, and wormholes give large corrections.
- Harlow–Usatyuk–Zhao: the Gram matrix has rank one.
- Marolf–Maxfield and Hsin et al.: the Hilbert space is formed by quotienting out null states.

So "the correction must kill infinitely many directions" is the known infinite-to-one-dimensional collapse, restated with a rank inequality. Nothing new is learned about the wild hypothesis.

**Verdict:** not worth keeping.

Sources:
- [Harlow, Usatyuk, Zhao, arXiv:2501.02359](https://arxiv.org/html/2501.02359v2)
- [JHEP version (JHEP02(2026)108)](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Usatyuk, Wang, Zhao, Closed universes in 2D gravity, arXiv:2402.00098](https://arxiv.org/pdf/2402.00098)
- [SciPost submission (UWZ)](https://scipost.org/submissions/scipost_202406_00057v1)
- [Marolf, Maxfield, Transcending the ensemble, arXiv:2002.08950](https://arxiv.org/pdf/2002.08950)
- [JHEP10(2025)166](https://link.springer.com/article/10.1007/JHEP10(2025)166)
- [arXiv:2606.04575](https://arxiv.org/html/2606.04575v1)
