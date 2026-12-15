# Almost surely, fluctuating dark energy exceeds matter by every factor, with both signs, at arbitrarily late epochs

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [060-almost-surely-fluctuating-dark-energy-exceeds-matter-by-ever-try2.lean](060-almost-surely-fluctuating-dark-energy-exceeds-matter-by-ever-try2.lean)

## Result

In almost every cosmic history, the ratio of dark energy to ambient density is unbounded above and unbounded below, and it stays so however late one starts looking. For every factor `M` and every epoch `K`, there is a later epoch where dark energy is above `+M` times the ambient density, and another later epoch where it is below `-M` times the ambient density.

- The hypothesis says that the typical (r.m.s.) size of dark energy matches matter at each epoch, within a fixed factor. The result says that no single history keeps this balance: with probability one, each history breaks it by every factor, in both directions, infinitely often.
- The case `M = 1` says that the total density `rhoM + rhoL` almost surely becomes negative at arbitrarily late epochs. A flat Friedmann equation with this total density as its source has no real expansion rate at those epochs.
- The hypothesis gives sign changes only positive probability at each pair of epochs. Here infinitely many changes of sign occur with probability one.

The result does not say how long one must wait for a given `M`. Epochs are the discrete sampled epochs of the history.

## How it follows from the hypothesis

1. **Generating function on a fixed past** (`pois_pgf`, `pgf`). Fix the shell counts up to epoch `K`, with total `n`. Summing over the later Poisson shells, the conditional mean of `z^N` at epoch `K+d` is `z^n exp(D(z-1))`, where `D = V(K+d) - V(K)`.
2. **Second-moment bound** (`pz`). Comparing the means of `z^N` and `z^(2N)` shows that `z^N` exceeds half its conditional mean with conditional probability at least `exp(-D(z-1)^2)/4`.
3. **From size of `z^N` to size of the fluctuation** (`one_add_le`, `dev`). Take `z = 1 ± L/√D` with `L = 9M'+8`. The event in step 2 then forces `±(N' - D) > M'√D` for the number `N'` of new atoms. The probability bound is `exp(-L^2)/4`, which does not depend on the epoch.
4. **The past is forgotten** (`V_unb`, `step`). The FRW scaling makes `V` unbounded. Whatever the fixed past was, a late enough epoch makes its contribution smaller than `√V`. So every finite past leads to a fluctuation beyond `M√V`, of either chosen sign, with conditional probability at least a constant that depends only on `M`.
5. **From a uniform chance to certainty** (`glue`, `tail_null`, `exc`). Let `G` be the histories with no such fluctuation after epoch `K0`, and `A_n` those with none between `K0` and `K0+n`. Summing step 4 over all finite pasts gives `P(G) ≤ C P(A_n \ G)` with `C` fixed. The sets `A_n \ G` shrink to the empty set, so `P(G) = 0`.
6. **Back to dark energy** (`big`, `main`). Clause (1) of the hypothesis gives `rhoL = α (N-V)/V`. Clause (2) gives `|α|/√V ≥ rhoM/10` at every epoch, with one fixed `α`. A fluctuation beyond `10 M √V` is therefore a dark energy beyond `M rhoM`. Either sign of `α` works, because step 5 covers both signs of the fluctuation.

Clause (3), on sign changes, is not used. Its content is recovered in the stronger almost-sure form.

## Why the hypothesis is needed

`needs` uses a world with the same expansion, matter and sprinkling, but with dark energy `(-1)^k rhoM`. This dark energy is exactly as large as matter at every epoch and changes sign at every step, yet the result fails for it, since it never exceeds matter. Being comparable to matter and changing sign is therefore not enough.

The result comes from the two wild ingredients together: dark energy is the accumulated Poisson noise of spacetime atoms, and its one fixed coupling keeps that noise at the scale of the ambient density at all epochs.

```lean
open MeasureTheory

/-- In the history `ω`, the ratio of dark energy to ambient density is unbounded in both
directions at late times: for every factor `M` and every epoch `K`, some epoch after `K` has
dark energy above `M` times the ambient density, and some epoch after `K` has dark energy
below `-M` times the ambient density. -/
def SwingsForever (w : World) (ω : ℕ → ℕ) : Prop :=
  ∀ (M : ℝ) (K : ℕ),
    (∃ k, K ≤ k ∧ M * w.rhoM k < w.rhoL k ω) ∧
    (∃ k, K ≤ k ∧ w.rhoL k ω < -(M * w.rhoM k))

/-- Almost every history swings forever. -/
def Result (w : World) : Prop := ∀ᵐ ω ∂w.P, SwingsForever w ω
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Verdict: not worth keeping as a new result.** At best it is a rigorous formalization of something the literature already says.

**MATCH**
- The claim and `Result` have the same quantifiers: for almost every ω, for all M and K, some k ≥ K has rhoL > M·rhoM and some k ≥ K has rhoL < −M·rhoM.
- "Matter" in the headline has to be read as `rhoM`, which is matter plus radiation. The body says "ambient density", which is correct.
- The M = 1 remark (negative total density) and the infinitely many sign changes both follow directly from `Result`.
- The Friedmann sentence is commentary. `World` contains no Friedmann equation, and `rhoM` and `V` are fixed, with no back-reaction from dark energy.

**FROM_WILD (a narrow YES)**
- *Why YES:* clause (1), rhoL = α(N−V)/V with α ≠ 0, is the central wild claim, and the result depends on it. Without it `rhoL` is arbitrary, and the `(-1)^k rhoM` counterexample shows that comparable size plus sign changes is not enough.
- *Clause (2) is decorative:* `World.scaling` already gives 1/√V ≥ c·rhoM for some c > 0. With any α ≠ 0, clause (1) then gives the result for every M, because a constant factor is absorbed into M. The text's claim that the result needs "the two wild ingredients together" is therefore wrong. The comparability comes from the modelling assumption V ~ t⁴, rhoM ~ t⁻².
- *Clause (3) is unused,* as the author admits.
- *The rest is standard probability:* (N−V)/√V is almost surely unbounded in both directions along any V → ∞. This follows from the central limit theorem plus a zero-one law, and is the qualitative part of the law of the iterated logarithm. The physics enters through a one-line substitution.

**NOVELTY**
- **Das, Nasiri and Yazdi 2023**, https://arxiv.org/html/2304.03819v2, Sec. 4.3, is the decisive prior statement. It says "an evolution will almost surely reach a point where the random fluctuations in Λ will cause H² to become negative", and that it is "only a matter of how long the evolution according to this model lasts before this happens". The fetched passage attaches no condition on α. This is the result's main physical consequence (M = 1, negative sign), with the same "almost surely, given enough time" logic.
- **Ahmed, Dodelson, Greene and Sorkin 2002**, https://arxiv.org/abs/astro-ph/0209274, is the hypothesis's own source. It says that for α ≈ 1 "there will inevitably be times during which the total effective energy density" goes negative, and such runs are terminated.
- **Barrow 2006**, https://arxiv.org/abs/gr-qc/0612128, notes that half the fluctuations are negative and that large negative ones contradict H² > 0. He uses this to bound α.
- **Follow-up papers:** search summaries report the same breakdown or recollapse in https://arxiv.org/abs/1210.2589 and https://arxiv.org/abs/2307.13743. I did not read either in full.
- **Not found in print:** the exact statement for every M, both signs and arbitrarily late epochs, or any use of the iterated logarithm law for everpresent Λ. I don't count that as novelty, because it is a routine corollary of textbook probability applied to the published ansatz.

**Differences from the literature**
- The papers use a dynamical model in which Λ feeds back on the expansion, and their runs stop at H² < 0. Here the background is fixed forever.
- That makes "arbitrarily late epochs" physically doubtful. By the result's own M = 1 case, the assumed FRW background has already failed by then.

**Searches and limits**
- I searched for everpresent Λ with negative total density, with "almost surely", "random walk" and "iterated logarithm", for Barrow's constraint, for simulation crashes, and for the Poisson iterated logarithm law.
- Quotes come from a tool's extraction of the HTML versions. The last part of 2304.03819 was not read, and the PDF of 1703.06265 was unreadable.
- The Poisson iterated logarithm search found no clean textbook page, so that point rests on standard knowledge.
