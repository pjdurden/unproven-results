# In a closed universe with one real state, every overlap between prepared states is a real number

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [022-in-a-closed-universe-with-one-real-state-every-overlap-betwe-try1.lean](022-in-a-closed-universe-with-one-real-state-every-overlap-betwe-try1.lean)

## Result

For every pair of path-integral preparations `a`, `b` of the closed universe, the nonperturbative overlap `G a b` has zero imaginary part. Equivalently, `G a b = G b a`. No relative phase can be measured between any two ways of preparing the universe. As a consequence, interference terms carry no complex phase, and the inner product is symmetric under exchanging a preparation with its conjugate.

## How it follows from the hypothesis

1. A 2 by 2 matrix over a field with rank at most 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and so have rank 2 (`det_eq_zero_of_rank_le_one`).
2. Take the two-element family `![a, b]`. Path-integral positivity makes its Gram matrix Hermitian. This gives three facts: `G a a` and `G b b` have zero imaginary part, and `G b a = conj (G a b)` (`prepGram_herm`, `im_eq_zero_of_star_eq`).
3. The complex Gram rank is at most 1 (part (ii)). By step 1, `G a a G b b - G a b G b a = 0`, so `G a a G b b = |G a b|²`.
4. The real Gram rank is at most 1 (part (iii)). By step 1, `Re G a a Re G b b - (Re G a b)² = 0`.
5. Take the real part of step 3, using the reality of the diagonal from step 2. This gives `Re G a a Re G b b = (Re G a b)² + (Im G a b)²`. Subtracting step 4 leaves `(Im G a b)² = 0`, so `Im G a b = 0` (`im_zero_aux`).

## Why the hypothesis is needed

Positivity alone does not force the overlaps to be real, and neither does one-dimensionality over ℂ. Consider the world whose nonperturbative kernel comes from the feature vector `phaseVec`: state 0 is `1` and every other state is `i`. Its Gram matrices are positive semidefinite and have complex rank 1. Even so, `G 0 1 = 1 · conj(i) = -i` has imaginary part `-1`. So the Result fails there. It is exactly the "real" clause (iii) of the hypothesis that rules this world out.

```lean
/-- Every nonperturbative overlap between prepared closed-universe states is real. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says that every `G a b` has zero imaginary part. The English goes further than that. It adds "no relative phase can be measured between any two ways of preparing the universe," that interference terms carry no complex phase, and that the inner product is symmetric "under exchanging a preparation with its conjugate." These are physical readings that `Result` does not state, and the last one has no meaning in the model, since the model has no conjugate preparations. The core claim "Im G a b = 0" does match. The equivalence "G a b = G b a" also follows, given Hermiticity. Because of the added material, the answer is NO.
- **FROM_WILD.** `Result` is just clause (iii) of the hypothesis ("the real span is ≤1-dimensional, i.e. the space is real") written in another way. It is the textbook fact that if every vector is a real multiple of one vector, all inner products are real. The derivation also doesn't need the wild part, the one-dimensionality over ℂ (clause ii). The modelling assumption `G_psd` alone gives Gaa·Gbb ≥ (Re Gab)² + (Im Gab)². Clause (iii) gives Gaa·Gbb = (Re Gab)². Together these force Im Gab = 0. So `Result` follows from the "real" adjective plus positivity, which is a restatement or special case of the hypothesis. The `phaseVec` counterexample in the write-up confirms this: what rules it out is exactly clause (iii). Nothing here depends on the physics claim that a closed universe has only one state.
- **NOVELTY.** Harlow–Usatyuk–Zhao (arXiv:2501.02359, JHEP 02 (2026) 108) state that the Hilbert space is "one-dimensional and real." Real overlaps are what "real" means in that statement, so nothing new is derived.
- **Verdict:** not worth keeping. It is a definitional restatement dressed up as a consequence.

Sources:
- [arXiv 2501.02359 (HUZ)](https://arxiv.org/html/2501.02359v2)
- [JHEP version](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [Follow-up: On observers in holographic maps, arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
- [Quanta coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/)
