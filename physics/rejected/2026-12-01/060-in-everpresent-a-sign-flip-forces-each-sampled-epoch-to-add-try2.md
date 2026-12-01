# In everpresent Λ, a sign flip forces each sampled epoch to add at least one whole spacetime atom

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [060-in-everpresent-a-sign-flip-forces-each-sampled-epoch-to-add-try2.lean](060-in-everpresent-a-sign-flip-forces-each-sampled-epoch-to-add-try2.lean)

## Result
Take any World that satisfies the hypothesis, and any two consecutive epochs k and k+1. There is a natural number n that lies strictly between the causal-past 4-volumes V_k and V_{k+1}, measured in Planck units. In other words, the expected number of spacetime atoms must cross an integer between every pair of consecutive sampled epochs. It follows that the causal past at epoch k holds more than k Planck 4-volumes: k < V_k for every k.

So the model cannot be sampled in time more finely than the atomic grain of spacetime. If two consecutive epochs were less than one atom apart in expected count, a sign flip of Λ between them would be impossible.

## How it follows from the hypothesis
1. Clause (1) holds almost surely at epochs k and k+1. Clause (3) says certain sign-flip events have positive probability. Together they give one actual history ω in which the flip happens and, at both epochs, ρ_Λ = α(N−V)/V. Proof: otherwise the flip event would be almost surely empty, so its probability would be 0 (lemma `exists_witness`, via `ae_iff`).
2. The coupling α is nonzero, so either α > 0 or α < 0.
   - If α > 0, use the "+ then −" half of clause (3).
   - If α < 0, use the "− then +" half.
   
   In both cases the signs of the fractions (N−V)/V come out the same: positive at k and negative at k+1 (lemmas `wl_pp`, `wl_pn`, `wl_np`, `wl_nn`).
3. Because V > 0, this means V_k < N_k and N_{k+1} < V_{k+1} (lemmas `frac_pos'`, `frac_neg'`).
4. The causal pasts nest, so they share their atoms: N_{k+1} = N_k + ω_{k+1} ≥ N_k (lemma `cnt_mono`). So the integer n = N_k satisfies V_k < n < V_{k+1}.
5. Induction gives k < V_k. The base case is V_0 > 0. For the step, if k < V_k < n_k then n_k ≥ k+1, so V_{k+1} > n_k ≥ k+1.

## Why the hypothesis is needed
The World W2 has t_k = k+1, ρ_M = t^(-2) and V_k = t_k^4/64, which satisfies the FRW scaling, together with the genuine Poisson sprinkling law. Here V_0 = 1/64 and V_1 = 1/4, and no integer lies between them, so Result fails.

The argument needs three ingredients together:
- the atom-counting form of Λ from clause (1);
- the shared, nested atoms, which make N nondecreasing;
- the sign changes from clause (3). Either half of clause (3) may be the one used, depending on the sign of α.

The rigid ratchet "N never decreases" combined with a forced downward crossing of N−V is what requires an integer to fit in between.

```lean
/-- Between any two consecutive epochs the expected atom count crosses an integer,
and the causal past at epoch `k` holds more than `k` Planck 4-volumes. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, w.V k < (n : ℝ) ∧ (n : ℝ) < w.V (k + 1)) ∧
    ∀ k : ℕ, (k : ℝ) < w.V k
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH (No).** Result says two things: for each k, some integer n lies strictly between V_k and V_{k+1}, and k < V_k. The English summary and the body's "expected count must cross an integer" say the same, but the headline and closing paragraph claim more:
- The title says "each sampled epoch adds at least one whole spacetime atom." That is false. With V_k = 0.9 and V_{k+1} = 1.1, an integer lies between them but the volume grows by only 0.2.
- The closing paragraph says "if two consecutive epochs were less than one atom apart in expected count, a sign flip would be impossible." The same example disproves it.

These sentences claim more than the Lean Result does.

**2. FROM_WILD (No).** The Result is a fact about Poisson counting, not about dark energy:
- The proof only uses that N_k is an integer, that it never decreases (nested pasts), and that the sign of (N−V)/V flips at every pair of consecutive epochs.
- In fact, P(N_k > V_k and N_{k+1} < V_{k+1}) > 0 holds exactly when an integer lies in (V_k, V_{k+1}). That depends only on the shared-sprinkling model, which is a modelling assumption.
- The wild physics plays no role. Clause (2), "always comparable to ρ_M", is never used. The coupling α only has to be nonzero.
- "Flips at every consecutive pair of epochs" is something the formalisation adds for a discrete grid. It is not in the physics, where Λ changes sign about once per Hubble time and V at any sampled cosmic epoch is around 10^240 Planck units. So "an integer fits between V_k and V_{k+1}" and "k < V_k" are trivially true and empty in any real application.
- The W2 counterexample only shows that a grid sampled below Planck scale breaks the formalisation's own clause (3). It says nothing about everpresent Λ.

**3. NOVELTY (Not found).** I searched for "everpresent Lambda causal set sign change requires integer between causal past volumes consecutive epochs". It returned the original paper and later papers on the model, but nothing on this constraint. That is unsurprising, since the result is an artifact of the formalisation and not a physics statement. Verdict: discard.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin – Everpresent Λ (astro-ph/0209274)](https://pdf.arxiv.org/abs/astro-ph/0209274)
- [ar5iv: Everpresent Λ](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274)
- [Das, Nasiri, Yazdi – Aspects of Everpresent Λ (I), arXiv:2304.03819](https://arxiv.org/abs/2304.03819v2)
- [arXiv:1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
- [arXiv:2611.06102](https://arxiv.org/pdf/2611.06102)
- [arXiv:0710.1675](https://www.arxiv.org/pdf/0710.1675)
