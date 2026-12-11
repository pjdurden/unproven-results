# Everpresent Λ sign flips need the causal past to grow by a whole spacetime atom per flip

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [060-everpresent-sign-flips-need-the-causal-past-to-grow-by-a-who-try3.lean](060-everpresent-sign-flips-need-the-causal-past-to-grow-by-a-who-try3.lean)

## Result

Take any World that satisfies the hypothesis. Then:

1. **An integer volume between every two epochs.** For every epoch k there is an integer n with V_k < n < V_{k+1}. The volume of the causal past, in Planck units, must cross an integer between any two consecutive epochs.
2. **A lower bound on volume growth.** For all k ≤ m, V_m − V_k > m − k − 1. Between epochs k and m the causal past gains more than m − k − 1 Planck 4-volumes.
3. **No more epochs than atoms.** For every k, V_k > k. The number of epochs before epoch k is less than the expected number of spacetime atoms in the past at epoch k.

Physically, this model's dark energy can only flip sign as finely in time as there are atoms to count. A time grid finer than one unit of expected atom number per step cannot carry the sign changes the hypothesis claims.

## How it follows from the hypothesis

1. **A witness history.** Clause (3) gives positive probability to the + to − event and to the − to + event at epochs k and k+1. Clause (1) holds almost surely at both epochs. A set of positive measure meets every set of full measure, so some history ω lies in the chosen sign-change event and also obeys ρ_Λ = α(N − V)/V at epochs k and k+1 (lemma `wit_of_ae`).
2. **Choosing the event by the sign of α.** If α > 0, use the + to − event. If α < 0, use the − to + event. In both cases N_k − V_k > 0 and N_{k+1} − V_{k+1} < 0 (lemmas `sgn_*`, `rel_pos_imp`, `rel_neg_imp`). So the past at epoch k has more atoms than its expected count, and the past at epoch k+1 has fewer.
3. **Counts never decrease.** Nested pasts share their atoms, so N_{k+1} = N_k + ω(k+1) ≥ N_k. The integer n = N_k therefore satisfies V_k < n ≤ N_{k+1} < V_{k+1} (lemma `atom_gap`). This is part 1 of the Result. The downward flip is the nontrivial one: the count cannot fall, so only the volume can overtake it, and to do that the volume has to pass an integer.
4. **Chaining the integers.** Call the integer for each k n_k. Then n_k < V_{k+1} < n_{k+1}, so the n_k strictly increase and n_{k+j} ≥ n_k + j.
5. **Volume growth.** For m = k + j + 1: V_m − V_k > n_{k+j} − n_k ≥ j = m − k − 1. This is part 2.
6. **Volume against epoch number.** n_0 > V_0 > 0, so n_0 ≥ 1. Then V_{j+1} > n_j ≥ n_0 + j ≥ j + 1, and V_0 > 0. This is part 3.

## Why the hypothesis is needed

World W2 has the same times and matter density as W1. Its volumes are V_k = 16^{k+1}/10000, with independent Poisson shell counts and ρ_Λ = 0. It meets every World axiom:
- V is positive and increasing.
- The FRW scaling holds with the constants 1/10000 and 1.
- The law is the exact Poisson cylinder law.

But V_1 = 256/10000 < 1, so part 3 of the Result fails. Without the hypothesis nothing ties the epoch grid to the atom count. The fixed coupling α turns the sign of ρ_Λ into the sign of N − V. The sign-flip clause then forces the volume across an integer every time.

```lean
def Result (w : World) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, w.V k < n ∧ (n : ℝ) < w.V (k + 1)) ∧
  (∀ k m : ℕ, k ≤ m → (m : ℝ) - k < w.V m - w.V k + 1) ∧
  (∀ k : ℕ, (k : ℝ) < w.V k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
**Match.** The three numbered English claims state exactly the three conjuncts of `Result`:
- some integer n has V_k < n < V_{k+1};
- V_m − V_k > m − k − 1 for k ≤ m;
- V_k > k.

The physical gloss ("a whole atom per flip", "the time grid can't be finer than one atom per step") adds interpretation but no extra formal claim. It is acceptable.

**From wild: no, for four reasons.**

1. **The content is elementary integer arithmetic, not physics.** The proof uses only two facts. The count N is a nondecreasing integer (cumulative sum of shell counts). And the formalized clause (3) requires N_k > V_k and N_{k+1} < V_{k+1} on some history. Together these force an integer between V_k and V_{k+1}. Parts 2 and 3 just chain this. The relationship to the hypothesis is close to a restatement: under the Poisson cylinder law, clause (3)'s probability is positive exactly when such an integer exists. So the Result is the support condition of clause (3), unpacked.

2. **The binding constraint is an artifact of how clause (3) was formalized, not of Everpresent Λ.** The Lean hypothesis demands a positive-probability sign flip in both directions between *every* pair of consecutive grid epochs. Sorkin/ADGS only say Λ changes sign over cosmic history, roughly once per Hubble time. The Result is really a constraint on how finely the modeller may choose the epoch grid. It is not a constraint the physics places on the universe.

3. **The wild ingredients do no work.** The comparability clause (2), |α|/√V ≈ ρ_M, is never used. Neither is the FRW scaling. α enters only through its sign. Any monotone integer counting process with "fluctuation changes sign at every step" would give the same theorem. So the "Λ ~ 1/√V ~ ρ_M" coincidence, which is the actual wild content, is irrelevant.

4. **The result is physically vacuous.** In Planck units the present causal-past volume is V ~ 10^240. "V_k > k" and "V grows by more than one Planck 4-volume per epoch" are trivially satisfied by any realistic epoch grid. They constrain nothing observable and say nothing about evolving-dark-energy data.

The counterexample W2 (V_1 = 256/10⁴ < 1) only shows that the World structure allows sub-Planckian toy volumes. It does not show that the physics hypothesis does real work.

**Novelty.** I searched for the specific lemma: everpresent Λ, causal set, sign change, an integer between volumes, a nondecreasing Poisson count. I found no statement of this lemma. Its triviality is a likely reason. The literature covers sign-changing Λ ~ 1/√V, but not this bound:
- [Das, Nasiri, Yazdi, Aspects of Everpresent Λ (I), arXiv:2304.03819](https://arxiv.org/abs/2304.03819v2)
- [Sorkin, arXiv:0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [The CMB in a Causal Set Universe, arXiv:0711.2904](https://arxiv.org/pdf/0711.2904)
- [Topology change / sign of the cosmological term, arXiv:2611.06102](https://arxiv.org/pdf/2611.06102)
- [Causal Sets review, arXiv:1001.4041](https://arxiv.org/pdf/1001.4041)

**Verdict: discard.** The result is a correct but trivial consequence of formalization choices and has no physical bite.
