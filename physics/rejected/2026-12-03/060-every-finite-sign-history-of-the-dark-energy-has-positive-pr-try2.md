# Every finite sign history of the dark energy has positive probability

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [060-every-finite-sign-history-of-the-dark-energy-has-positive-pr-try2.lean](060-every-finite-sign-history-of-the-dark-energy-has-positive-pr-try2.lean)

## Result
Fix any epoch `k` and any sequence of signs (σ_0, ..., σ_k). With positive probability, the dark energy at each epoch j ≤ k is strictly positive where σ_j = + and strictly negative where σ_j = −.

The hypothesis only says that a sign flip between two consecutive epochs has positive probability, and it says this for one pair of epochs at a time. The Result controls whole sequences of signs together. For example, the dark energy can alternate sign at every one of the first k epochs, or stay negative for any chosen number of epochs and then turn positive. No finite sign history is ruled out.

## How it follows from the hypothesis
1. **The formula holds at all epochs at once.** Clause (1) holds almost surely at each epoch. There are countably many epochs, so it holds at all of them together almost surely (`ae_all_iff`). The exceptional set `B` has measure zero.
2. **A whole number lies between consecutive volumes.** Apply clause (3) in the direction set by the sign of α. This gives a positive-probability set on which α·ρ_Λ is positive at epoch k and negative at epoch k+1. That set is not contained in `B`, so some history obeys the formula and has V_k < N_k and N_{k+1} < V_{k+1}. Nested pasts share their atoms, so N_k ≤ N_{k+1}. Hence the whole number N_k lies strictly between V_k and V_{k+1} (`gap_of`).
3. **Choose atom counts with the required signs.** Pick whole numbers m_j with V_j < m_j < V_{j+1}. Where a positive fluctuation is needed, set N_j = m_j. Where a negative one is needed, set N_j = m_{j−1}, or 0 when j = 0. This sequence never decreases (`tgt_mono`), and each N_j lies on the required side of V_j (`tgt_gt`, `tgt_lt`). The sign pattern is first corrected for the sign of α (`fl`, `tau`).
4. **Convert to shell counts.** Set s_0 = N_0 and s_j = N_j − N_{j−1}. Summing the shell counts gives back N_j (`shl_sum`).
5. **The configuration has positive probability.** By the Poisson law, the probability of these shell counts is a product of Poisson masses. Every shell volume is positive, so every factor is positive (`dV_pos`, `poisL_pos`).
6. **Conclude.** Outside `B`, every history with these shell counts has ρ_Λ = α(N_j − V_j)/V_j, with the required sign at every j ≤ k (`sign_ok`). So P(cylinder) ≤ P(target) + P(B) = P(target). Since P(cylinder) > 0, the target has positive probability.

## Why the hypothesis is needed
In the world `W0` the dark energy is identically zero. No sign pattern ever occurs there, so the Result fails. The proof uses each part of the claim:
- Clause (3) forces a whole number of atoms to fit inside every growth step of the causal past.
- The Poisson law gives every finite shell configuration positive weight.
- Nested causal pasts make the counts monotone, which ties the epochs together.
- The single coupling α turns count fluctuations into ρ_Λ with one fixed sign convention.

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∀ (k : ℕ) (σ : ℕ → Bool), 0 < w.P {ω | ∀ j ≤ k,
    (σ j = true → 0 < w.rhoL j ω) ∧ (σ j = false → w.rhoL j ω < 0)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
**Match.** The English says that for any k and any sign sequence σ_0..σ_k, the set of histories where ρ_Λ has sign σ_j at every j ≤ k has positive probability. That is exactly what `Result` says. The extra sentences ("can alternate at every epoch", "no finite sign history is ruled out") are instances of the same statement and claim nothing more.

**From the wild part: no.** The Result is a trivial consequence of the modelling assumptions, not of any physics.
- The modelling assumptions (independent Poisson shell counts, nested pasts) already give every finite shell configuration positive probability. That is just full support of the Poisson distribution.
- Clause (1) only fixes ρ_Λ as a deterministic function of the count N_j, with sign equal to sign(α)·sign(N_j − V_j). The proof then picks counts with the right signs and uses positivity of the cylinder set. Any model in which ρ_Λ's sign is set by a Poisson count fluctuation gives the same result.
- Clause (3), the sign-change clause, is used only to extract a technical fact: an integer lies strictly between V_k and V_{k+1}. That is a lattice-gap condition, not physics. Clause (3) is also already the k=1 case of the Result.
- Clause (2), which says ρ_Λ is always comparable to ρ_M, is never used. That clause is the actual wild content of the hypothesis: it is what explains the coincidence problem.
- So the Result is essentially a restatement and extension of clause (3) plus Poisson positivity. It is close to a special case of the hypothesis.

**Physically empty.** In Planck units V ~ t⁴ ~ 10²⁴⁰. The witnessing configurations need counts like N = 0 or N ≈ V_{k+1}, deviations of order V rather than √V. Their probabilities are around exp(−10²⁴⁰). "Positive probability" says nothing about what any observer would see. The physically meaningful questions (how often sign flips happen, with typical deviations of order √V, and what their correlation time is) are not addressed. Note also that the formalisation uses α(N−V)/V, whereas Sorkin's Λ ~ 1/√V comes from a different mechanism (unimodular gravity with V conjugate to Λ). This doesn't matter for the verdict, since the conclusion is trivial either way.

**Novelty.** I ran one search: "Ahmed Dodelson Greene Sorkin everpresent Lambda sign changes fluctuating cosmological constant causal set". It found the original paper and later work, which describe Λ as fluctuating in both magnitude and sign as a stochastic process. None of them states the "every finite sign history has positive probability" lemma. It is too trivial to appear as a stated result, so I'm reporting it as not found, not as new.

**Verdict:** not worth keeping.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin, Everpresent Λ, astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
- [Aspects of Everpresent Λ (I), 2304.03819](https://arxiv.org/html/2304.03819v2)
- [Zwane, Afshordi, Sorkin, 1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
- [Sorkin, 0710.1675](https://ar5iv.labs.arxiv.org/html/0710.1675)
