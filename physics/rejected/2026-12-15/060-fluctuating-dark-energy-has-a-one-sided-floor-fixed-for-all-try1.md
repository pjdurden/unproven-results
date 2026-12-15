# Fluctuating dark energy has a one-sided floor fixed for all time, and no finite sign record excludes a later excess over matter by any factor

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [060-fluctuating-dark-energy-has-a-one-sided-floor-fixed-for-all-try1.lean](060-fluctuating-dark-energy-has-a-one-sided-floor-fixed-for-all-try1.lean)

## Result

Suppose dark energy is the causal-set fluctuation described in the hypothesis. Then there is a preferred sign `s = +1` or `s = -1`, the same for the whole cosmic history, such that:

1. **A frozen floor on one side.** At every epoch `k`, almost surely, `s * rhoL k` is at least `-(10 * sqrt(V j) * rhoM j)`, for every epoch `j`. The bound read off at any one epoch holds at all epochs, past and future. Since `rhoM ~ t^(-2)` and `V ~ t^4`, its size does not drift beyond constant factors.
2. **No ceiling on the other side, whatever has been seen.** Take any finite list of signs for dark energy at epochs `0, ..., K`, and any factor `M`. With positive probability, one and the same history shows exactly that list of signs and then has `s * rhoL (K+1) > M * rhoM (K+1)`.

In plain terms, "always comparable to the ambient density" is a statement about r.m.s. size only. No record of past signs, however long or regular, excludes dark energy exceeding matter by any chosen factor at the next epoch. This unbounded excess occurs in only one sign. The result says these probabilities are positive, not that they are large.

The surprising step is that the hypothesis only mentions sign flips between two neighbouring epochs. Atom counting turns this into complete freedom of sign patterns over any finite number of epochs.

## How it follows from the hypothesis

1. **Choose the sign.** Let `s` be the sign of the coupling `α`, and `a = |α| > 0`. Clause (1) gives `s * rhoL k = a (N_k - V_k)/V_k` almost surely. So `s * rhoL k` is positive exactly when `N_k > V_k`, and negative exactly when `N_k < V_k`.
2. **Floor.** Atom counts cannot be negative, so `s * rhoL k ≥ -a`. Clause (2) at epoch `j` gives `a^2 ≤ 100 rhoM_j^2 V_j`, so `a ≤ 10 sqrt(V_j) rhoM_j`. This proves part 1.
3. **Sign flips force an integer between consecutive volumes.** By clause (3), some history has `s * rhoL` positive at `k` and negative at `k+1`. Nested pasts keep their atoms, so `V_k < N_k ≤ N_(k+1) < V_(k+1)`. Hence there is an integer `m_k` with `V_k < m_k < V_(k+1)`, for every `k`.
4. **Build a history for any sign pattern.** To make `s * rhoL k` positive, set `N_k = m_k`. To make it negative, set `N_k = m_(k-1)`, or `0` when `k = 0`. Then `N_k ≤ m_k ≤ N_(k+1)`, so these counts never decrease, and they come from a genuine assignment of atoms to shells.
5. **Add the final excess.** At epoch `K+1`, choose a count `L ≥ m_K` large enough that `a (L - V)/V > M rhoM`. This is possible because `a > 0`.
6. **Positive probability.** Every shell has positive volume, so the Poisson law gives every finite list of shell counts positive probability. Discarding the null set where clause (1) fails leaves this probability positive.
7. **Translate back.** If `α < 0`, apply steps 4 to 6 to the reversed sign pattern.

## Why the hypothesis is needed

The definition of a `World` places no restriction on dark energy. In the world `W0`, with the same expansion, matter and Poisson sprinkling but `rhoL = 0`, dark energy never has a positive sign. The event in part 2 is then empty for a record that starts with `+`, so the Result fails. The theorem `needs` proves this.

All three clauses of the hypothesis are used. The Poisson form gives the link to atom counts, the r.m.s. comparability fixes the floor, and the sign changes supply the integers `m_k`. Without those integers, some sign patterns could be impossible, because a count that can only grow may be unable to fall below the mean again by the next epoch.

```lean
open MeasureTheory

/-- In the history `ω`, the signs of the dark energy at epochs `0, ..., K` are exactly those
listed by `σ` (`true` for strictly positive, `false` for strictly negative). -/
def SignRecord (w : World) (K : ℕ) (σ : ℕ → Bool) (ω : ℕ → ℕ) : Prop :=
  ∀ k ≤ K, (σ k = true → 0 < w.rhoL k ω) ∧ (σ k = false → w.rhoL k ω < 0)

/-- There is one preferred sign `s` such that
(1) on the side opposite to `s`, dark energy has a floor: the bound read off at any epoch `j`
    holds almost surely at every epoch `k`;
(2) on the side of `s` there is no ceiling: after any finite sign record, dark energy exceeds
    the ambient density by any prescribed factor `M` with positive probability. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ j k : ℕ, ∀ᵐ ω ∂w.P,
      -(10 * Real.sqrt (w.V j) * w.rhoM j) ≤ s * w.rhoL k ω) ∧
    (∀ (K : ℕ) (σ : ℕ → Bool) (M : ℝ),
      0 < w.P {ω | SignRecord w K σ ω ∧ M * w.rhoM (K + 1) < s * w.rhoL (K + 1) ω})
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The headline and the formal core of points 1 and 2 track Result, but the prose adds a claim that Result does not contain and that the hypothesis refutes.
- The English says: "This unbounded excess occurs in only one sign." In context, the excess is dark energy over *matter* by any chosen factor.
- Result (1) only gives the disfavoured sign a floor that is constant in absolute size, about -|α|. Ambient density falls as t^(-2), so this floor grows without limit relative to matter.
- The excess is also attained. The history with N_k = 0 has positive probability and gives s·rhoL_k = -|α|. Clause (2) gives |α| ≥ sqrt(V_k)·rhoM_k/10, so |rhoL_k|/rhoM_k ≥ sqrt(V_k)/10, which tends to infinity.
- In the author's own model W1, the empty history has rhoL = -1 while rhoM = 1/t². For any factor M, the "floored" sign therefore also exceeds M times matter at all late enough epochs, with positive probability.
- The true asymmetry is only this: at a *fixed* epoch, one side is bounded and the other is not. The prose blurs this into a claim about excess over matter.
- The floor is physically almost empty. At epoch k it allows an opposite-sign density of up to 10·sqrt(V_k) times ambient, an enormous factor for a late universe in Planck units. The English does not say so.

**FROM_WILD.** The hypothesis is logically used, since W0 fails Result. However, the content is elementary Poisson support facts passed through the assumed formula.
- **Floor:** this is just N ≥ 0, so (N-V)/V ≥ -1. Clause (2) only rewrites |α| as 10·sqrt(V_j)·rhoM_j. "Holds at every epoch j" restates that α is constant.
- **No ceiling:** a Poisson variable has unbounded support, so this holds at any mean and any nonzero coupling. It has nothing to do with dark energy being comparable to matter.
- **Any sign record:** independent Poisson shells give every finite list of counts positive probability, which is already built into `World.law`. What remains is choosing a non-decreasing integer sequence above or below the V_k.
- **Sign-change clause:** it only supplies an integer strictly between V_k and V_(k+1). That is automatic once a shell has volume above 1 in Planck units, as in any realistic cosmology. The "surprising step" therefore matters only for artificially fine epoch spacing.
- **`needs` / W0:** setting rhoL = 0 shows only that an unconstrained function need not behave like a Poisson fluctuation. It does not show that the wild physics does any work.
- **Physical weight:** the probabilities are positive but can be absurdly small (the empty history has probability e^(-V)). "Not excluded" is therefore a statement about support, not a prediction.

**NOVELTY.** I found no statement of the combined result (one-sided floor, arbitrary finite sign record, then unbounded excess). This reflects a limited search, and the ingredients are textbook.

Searches run:
- everpresent Lambda with Poisson lower bound, skewness and sign changes
- everpresent Lambda with large excess over matter and sign sequences
- everpresent Lambda with "bounded below", "lower bound" or "any sign pattern" (extended search)

Papers checked, using tool extraction rather than a full reading:
- https://arxiv.org/abs/astro-ph/0209274 and https://ar5iv.labs.arxiv.org/html/astro-ph/0209274 (source paper). It drives Λ by a sign-symmetric random walk, S(N)/N. It reports sign changes, and says large α eventually makes the total energy density negative. No floor or sign asymmetry was found. Its model is not the Lean formula α(N-V)/V, so the asymmetry comes from the formalisation and not from the cited model.
- https://ar5iv.labs.arxiv.org/html/2304.03819 (Aspects of Everpresent Λ I). It replaces the Poisson law with a normal one, which removes the floor. No sign-sequence probabilities were found. The last quarter or so of the text was not read.

Seen only in search results, not opened:
- https://arxiv.org/abs/1703.06265 (tests of everpresent Λ; sign change roughly once per Hubble time)
- https://arxiv.org/pdf/1210.2589 (structural stability)
- https://arxiv.org/pdf/gr-qc/0612128 (strong constraint on everpresent Λ)

**Verdict:** not worth keeping. It is a correct but elementary fact about Poisson support, and its closing physical gloss is false over cosmic time.
