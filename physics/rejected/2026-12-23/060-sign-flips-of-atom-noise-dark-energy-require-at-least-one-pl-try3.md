# Sign flips of atom-noise dark energy require at least one Planck 4-volume of growth between epochs

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [060-sign-flips-of-atom-noise-dark-energy-require-at-least-one-pl-try3.lean](060-sign-flips-of-atom-noise-dark-energy-require-at-least-one-pl-try3.lean)

## Result
Take any World that satisfies the hypothesis, with volumes in Planck units. Then for every pair of consecutive epochs there is a natural number n with V_k < n < V_{k+1}. In words, the causal past grows past a whole number of Planck 4-volumes between any two sampled epochs. It follows that V_k > k for every k: at epoch k the causal past holds more than k Planck 4-volumes. So a cosmic history that obeys the hypothesis cannot be sampled more finely than about one Planck 4-volume of past growth per epoch. The FRW kinematics in `World` do not impose this by themselves. It comes from dark energy being the counting noise of discrete atoms whose sign flips.

## How it follows from the hypothesis
1. Clause (1) holds almost surely at epochs k and k+1. Clause (3) gives positive-probability sign-change sets, and a set of positive measure cannot lie inside a null set. So each such set contains a history ω where both identities ρ_Λ = α(N−V)/V hold exactly (lemma `exists_of_pos_ae`).
2. The pasts are nested and share their atoms. So the counts are integers with N_k(ω) ≤ N_{k+1}(ω) (`cnt_mono`).
3. Split on the sign of the fixed coupling α ≠ 0.
   - If α > 0, use the + to − set. There α(N_k−V_k)/V_k > 0 and α(N_{k+1}−V_{k+1})/V_{k+1} < 0. This gives N_k > V_k and N_{k+1} < V_{k+1} (`sgn_pp`, `sgn_pn`, `num_pos`, `num_neg`).
   - If α < 0, use the − to + set. The same two inequalities on the counts follow.
   - Either way, n = N_k(ω) is an integer with V_k < n ≤ N_{k+1} < V_{k+1}. Each sign of α needs a different direction of clause (3), so the proof uses the whole clause.
4. Induction: V_0 > 0. If k < V_k, then the integer n from step 3 satisfies k < n, so k+1 ≤ n < V_{k+1}. Hence V_k > k for all k.

## Why the hypothesis is needed
The world W2 keeps the FRW time grid and densities but uses past volumes V_k = t_k^4/512. These volumes satisfy the scaling condition with constants 1/512 and 1. W2 carries its own genuine unit-density Poisson sprinkling, built as an infinite product of Poisson laws on the shell volumes. Its dark energy is identically zero. Here V_1 = 1/2 < 1, so the Result fails. Neither the kinematics nor the Poisson law alone stops the past volume from moving between epochs without crossing an integer. The constraint appears only when dark energy is the fixed-coupling atom-count fluctuation and must flip sign in both directions between every pair of consecutive epochs.

```lean
/-- Between consecutive epochs the causal-past 4-volume (Planck units) crosses an integer,
and the past at epoch `k` exceeds `k` Planck 4-volumes. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, w.V k < (n : ℝ) ∧ (n : ℝ) < w.V (k + 1)) ∧
    ∀ k : ℕ, (k : ℝ) < w.V k
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
**On MATCH.** The headline overclaims. It says sign flips "require at least one Planck 4-volume of growth between epochs", and the body says the history "cannot be sampled more finely than about one Planck 4-volume of past growth per epoch". Result says neither. Its first conjunct only puts some integer strictly between V_k and V_{k+1}. V_k = 0.9 and V_{k+1} = 1.1 satisfies it with growth of 0.2. Per-step growth can be as small as you like, provided each step straddles an integer. Its second conjunct, V_k > k, is a cumulative average bound, not a per-epoch one. The literal body sentence ("grows past a whole number… between any two sampled epochs") does match. The title and the "sampling resolution" reading do not.

**On FROM_WILD.** The proof is a pigeonhole on integers. It uses three things, and none of them is the physics:
- Counts are natural numbers. That is the Poisson modelling assumption, not the wild claim.
- Counts never decrease along nested pasts. That is a modelling assumption too.
- Clause (3) requires a sign flip, in both directions, at every pair of consecutive sampled epochs. The Lean encoding adds this. The paper does not claim it: in Everpresent Λ, Λ wanders on a Hubble timescale, not at every arbitrary sampling step.

Given N_k > V_k and N_{k+1} < V_{k+1}, an integer must lie strictly between V_k and V_{k+1}. That is trivial arithmetic. The parts that are actually wild play no role: dark energy being the counting noise, the ρ_Λ ~ ρ_M coincidence (clause 2), and the √V scaling. The coupling α only sets the sign.

The conclusion is also empty as physics. Today V ~ 10^240 in Planck units, so "V_k > k" and "crosses an integer" say nothing observable. They are artifacts of how the per-epoch sign-flip requirement interacts with a discrete grid, not a consequence of the hypothesis. The counterexample W2 only shows that FRW kinematics alone permit V_1 < 1. That is not evidence that the result carries content.

**On NOVELTY.** One web search found nothing matching this integer-crossing or epoch-sampling statement, as expected for a toy artifact. It turned up only the standard Everpresent Λ material: Λ fluctuations come from √N Poisson noise in N ≈ V, with δΛ ~ V^(-1/2).

**Verdict:** not worth keeping.

Sources:
- [Everpresent Lambda (astro-ph/0209274)](https://arxiv.org/pdf/astro-ph/0209274)
- [Causal Sets: Discrete Gravity (gr-qc/0309009)](https://arxiv.org/pdf/gr-qc/0309009)
- [Aspects of Everpresent Λ (I) (2304.03819)](https://arxiv.org/pdf/2304.03819)
- [Fluctuations and Correlations in Causal Set Theory (2407.03395)](https://arxiv.org/pdf/2407.03395)
- [Dynamics of dark energy (hep-th/0603057)](https://arxiv.org/pdf/hep-th/0603057)
- [Causal Sets review (1001.4041)](https://arxiv.org/pdf/1001.4041)
