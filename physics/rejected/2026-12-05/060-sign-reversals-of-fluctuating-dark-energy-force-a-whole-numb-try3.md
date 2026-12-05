# Sign reversals of fluctuating dark energy force a whole number of spacetime atoms between epochs

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [060-sign-reversals-of-fluctuating-dark-energy-force-a-whole-numb-try3.lean](060-sign-reversals-of-fluctuating-dark-energy-force-a-whole-numb-try3.lean)

## Result

Take any World that satisfies the hypothesis, with volumes in Planck units (unit sprinkling density). Two things follow.

1. **Integer gap.** For every pair of consecutive epochs k and k+1, some whole number n satisfies V(k) < n < V(k+1). Between two neighbouring epochs, the causal-past 4-volume must pass an integer.
2. **Volume bound.** For every k, V(k) > k. By epoch k the causal past holds more than k Planck 4-volumes.

So the sampled cosmic history cannot be finer than the atomic granularity of spacetime. If the hypothesis's sign reversals are to happen between every pair of neighbouring epochs, the count of such epochs up to k is less than the causal-past volume at epoch k.

## How it follows from the hypothesis

1. **A good history exists.** Fix k. Clause (1) at epochs k and k+1 holds almost surely, so the two equalities hold together almost surely. Clause (3) gives positive probability to each reversal direction. Lemma `exists_good_of_pos` shows that a positive-measure set must contain a history where the almost-sure equalities hold. Which direction to use depends on the sign of α:
   - if α > 0, take the "+ then −" set;
   - if α < 0, take the "− then +" set.
2. **Signs of the fluctuations.** Let q_j = (N_j − V_j)/V_j. Lemma `sign_core` shows that in both cases q_k > 0 and q_{k+1} < 0. The sign of α cancels out.
3. **Comparing counts with volumes.** Since N − V = q·V (lemma `sub_eq_q`) and V > 0, we get N_k > V_k and N_{k+1} < V_{k+1}.
4. **Nesting.** The pasts nest and share their atoms, so N_k ≤ N_{k+1}, because `cnt (k+1) = cnt k + ω(k+1)`. Then n = N_k is a whole number with V_k < n < V_{k+1}. This is the first part of the Result.
5. **Climbing.** By induction, the integers n_k from step 4 satisfy n_k ≥ k+1:
   - V_0 > 0 forces n_0 ≥ 1;
   - n_k < V_{k+1} < n_{k+1} forces n_{k+1} > n_k.
   
   Then V_{k+1} > n_k ≥ k+1, and V_0 > 0. This gives V(k) > k.

What does the work is that dark energy is a count of discrete atoms (an integer) and that nested pasts keep their atoms (the count never decreases). Together they mean one reversal direction can only happen once the growing volume overtakes an atom count that already exists.

## Why the hypothesis is needed

The `needs` world W_n is an ordinary FRW-type world with ρΛ ≡ 0:
- times t_k = 2^{k+1};
- ρM = t^{-2};
- V_0 = 255.5 and V_k = t_k^4 for k ≥ 1, so V_1 = 256;
- independent Poisson shell counts built with `Measure.infinitePi`, which satisfy the frozen `law`.

The scaling bounds hold with a = 1 and A = 16. There is no integer strictly between 255.5 and 256, so the Result fails. All the World structure, including a genuine Poisson sprinkling, is consistent with a sampling too fine for the Result. The constraint comes only from requiring dark energy to *be* the atom-count fluctuation and to reverse sign. A continuum noise term, or a constant Λ, puts no condition on the epoch volumes.

```lean
/-- Between consecutive epochs the causal-past 4-volume (Planck units) passes a whole number,
and at epoch `k` the causal past exceeds `k` Planck 4-volumes. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, w.V k < (n : ℝ) ∧ (n : ℝ) < w.V (k + 1)) ∧
  ∀ k : ℕ, (k : ℝ) < w.V k
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** Items 1 and 2 of the English claim do match Result: some integer n has V_k < n < V_{k+1}, and V_k > k. The title and the commentary claim more than that. "Force a whole number of spacetime atoms between epochs" reads as if at least one atom is added between epochs, but Result only puts an integer between two real volumes. "The sampled cosmic history cannot be finer than the atomic granularity of spacetime" is also more than an integer sitting between neighbouring volumes. Because of this overclaim, and the rule that unsure means NO, I answer NO.
- **FROM_WILD.** Result depends on the formalisation, not on the physics. The key step is clause (3), which demands positive probability of a sign reversal between every pair of sampled epochs. That clause is the encoder's own choice: ADGS only say Λ changes sign over cosmic time, not between every pair of arbitrarily chosen sample points. Add that the counts are integers and that nested pasts never lose atoms (both built into `cnt` and the `World` structure). Then the "+ then −" event needs N_k > V_k and N_k ≤ N_{k+1} < V_{k+1}, so an integer must lie in (V_k, V_{k+1}). That is an elementary pigeonhole fact about Poisson counts on a discrete grid.
  - The coupling α, clause (2) on size comparable to ρM, and the whole "Λ is Poisson noise" idea play no real part. Only the sign of α is used, and it cancels.
  - The counterexample world W_n (V_0 = 255.5, V_1 = 256) shows only that you can choose a fine enough sampling grid. That is a modelling artifact, not physics.
  - Physically the bound is empty. At cosmological epochs V is about 10^240 Planck 4-volumes, so V_k > k and the integer gap hold trivially for any realistic sampling.
  - The hypothesis is a hook that tells us nothing about dark energy or causal sets.
- **NOVELTY.** I found nothing like this as a published result, almost certainly because it is a trivial by-product of the formalisation rather than a physics statement. The literature I found covers the original proposal, Sorkin's 2007 review, Barrow's 2007 constraint and the 2023 review by Das, Nasiri and Yazdi. None of them states an integer-gap or volume-versus-epoch-count bound. One search (on ADGS, everpresent Λ, sign change and discreteness constraints).
- **Verdict:** don't keep it. The English overclaims, and Result comes from integer counting plus a sampling-grid artifact in clause (3), not from Λ being causal-set noise.

Sources:
- [Everpresent Λ, arXiv astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
- [ar5iv version of astro-ph/0209274](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274)
- [Sorkin 2007, arXiv 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Barrow, A Strong Constraint on Ever-Present Lambda, gr-qc/0612128](https://arxiv.org/pdf/gr-qc/0612128)
- [Aspects of Everpresent Λ (I), arXiv 2304.03819](https://arxiv.org/pdf/2304.03819)
