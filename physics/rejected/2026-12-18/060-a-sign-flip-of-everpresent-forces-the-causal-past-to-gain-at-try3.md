# A sign flip of everpresent Λ forces the causal past to gain at least one whole atom between epochs

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [060-a-sign-flip-of-everpresent-forces-the-causal-past-to-gain-at-try3.lean](060-a-sign-flip-of-everpresent-forces-the-causal-past-to-gain-at-try3.lean)

## Result

In any world satisfying the hypothesis, every pair of consecutive epochs has a whole number strictly between their causal-past 4-volumes (in Planck units). In symbols: for every `k` there is a natural number `n` with `V_k < n < V_{k+1}`.

In plain terms, the sampled epochs can never be so close together that the causal past grows by less than one "spacetime atom". The reason comes from the dark-energy sign changes. A flip from overdense to underdense (in atoms) can only happen if the volume outgrows an atom count that is already above it, and that is impossible unless an integer fits between the two volumes.

## How it follows from the hypothesis

1. From the hypothesis, take the coupling `α ≠ 0`, the almost-sure law `ρΛ_k = α (N_k − V_k)/V_k` (clause 1) and the two-way sign-change clause (3). Suppose, for contradiction, that at some epoch `k` there is no integer in `(V_k, V_{k+1})`.
2. The pasts are nested and share their atoms, so the atom count never decreases: `N_{k+1} = N_k + ω_{k+1} ≥ N_k` (lemma `cnt_succ`, giving `hcnt`).
3. Choose the sign-change event by the sign of `α`. If `α > 0`, take `{ρΛ_k > 0, ρΛ_{k+1} < 0}`. If `α < 0`, take `{ρΛ_k < 0, ρΛ_{k+1} > 0}`. In either case, on the almost-sure set where clause 1 holds at `k` and `k+1`, the event means `(N_k − V_k)/V_k > 0` and `(N_{k+1} − V_{k+1})/V_{k+1} < 0` (lemmas `sgn1` to `sgn4`).
4. Clearing the positive denominators gives `V_k < N_k` and `N_{k+1} < V_{k+1}`. Combined with step 2 this gives `V_k < N_k < V_{k+1}` (lemma `key`). So the integer `N_k` lies strictly between the two volumes, which contradicts the assumption in step 1.
5. So the chosen event is almost surely empty and has probability 0 (`ae_iff`, `measure_mono_null`). This contradicts clause (3), which says the event has positive probability.

## Why the hypothesis is needed

The world `W2` meets every structural requirement: FRW scaling, a genuine unit-density Poisson sprinkling with nested pasts, and `ρΛ ≡ 0`. Its volumes are `V_k = 2^{4(k+1)}/512`, so `V_0 = 1/32` and `V_1 = 1/2`, and no integer lies between them. The Result fails there.

The integer gap is not a consequence of the kinematics. It comes from requiring that a Poisson atom-count fluctuation change sign with positive probability. That depends on three things together: the atoms are discrete, nested pasts share them, and the sign flips. Clause (2) is not used.

```lean
open MeasureTheory

/-- Between any two consecutive epochs, the 4-volume of the causal past grows past a whole
number: some natural number lies strictly between `V k` and `V (k+1)`. -/
def Result (w : World) : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, w.V k < n ∧ (n : ℝ) < w.V (k + 1)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The Lean `Result` only says some integer n satisfies V_k < n < V_{k+1}. That does not mean the volume grows by at least 1. For example, V_k = 0.9 and V_{k+1} = 1.1 contain the integer 1 but grow by only 0.2. So the title ("gain at least one whole atom") and the plain-terms line ("can never… grow by less than one spacetime atom") claim more than the Lean statement. Also, the counterexample `W2` described in the English isn't in the supplied Lean, which only has `W0`, so that part is unverified. I'm not checking proof steps, as instructed.
- **FROM_WILD.** The result comes from integer bookkeeping, not from the physics:
  - N_k is a nondecreasing natural number.
  - A flip from N_k > V_k to N_{k+1} < V_{k+1} therefore forces V_k < N_k < V_{k+1}.
  - The only inputs are that atoms are discrete and that nested pasts share them, which are modelling assumptions in the `World` structure, plus clause (3).
  - Clause (3) itself is an artifact of the formalization. It requires positive-probability sign flips both ways between *every* pair of consecutive sampled epochs. The paper claims nothing that strong: Λ changes sign about once per Hubble time.
  - The "everpresent Λ" part, ρ_Λ ~ ρ_M via |α|/√V (clause 2), is not used at all. The coupling α only fixes which way the sign runs.
  - The conclusion is physically empty. In the real FRW model V_k ~ 10^240 in Planck units, so consecutive epochs are separated by vast numbers of integers. The result only bites for a sub-Planckian sampling grid, which no one models.
  - Overall it reads as a restatement of "Poisson counts are integers," dressed up as a consequence of the sign flip.
- **NOVELTY.** One standard web search ("everpresent Lambda causal set sign change Poisson fluctuation integer between volumes consecutive epochs") found the general everpresent-Λ literature: Ahmed–Sorkin on structural stability, Das–Nasiri–Yazdi on Λ flipping sign roughly every Hubble time, and Zwane et al. on cosmological tests. None of it states this integer-gap lemma, presumably because it's too trivial to state. I didn't fetch the papers' full text to confirm. Not worth keeping.

Sources:
- [Aspects of Everpresent Λ (I), arXiv:2304.03819](https://arxiv.org/abs/2304.03819v2)
- [Everpresent Lambda II: Structural Stability, arXiv:1210.2589](https://arxiv.org/pdf/1210.2589)
- [Cosmological Tests of Everpresent Λ, arXiv:1703.06265](https://arxiv.org/pdf/1703.06265)
- [Topology change and the Gauss–Bonnet term in causal set theory, arXiv:2611.06102](https://arxiv.org/pdf/2611.06102)
- [Original hypothesis source, astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
