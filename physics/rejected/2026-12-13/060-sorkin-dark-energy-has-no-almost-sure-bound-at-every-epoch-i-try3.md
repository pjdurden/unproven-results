# Sorkin dark energy has no almost-sure bound: at every epoch it can exceed matter by a factor √V/10

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [060-sorkin-dark-energy-has-no-almost-sure-bound-at-every-epoch-i-try3.lean](060-sorkin-dark-energy-has-no-almost-sure-bound-at-every-epoch-i-try3.lean)

## Result

At every epoch k, the set of causal-set histories on which the dark energy is at least √V_k/10 times the ambient density has positive probability:

P{ |ρ_Λ(k)| ≥ ρ_M(k) · √V_k / 10 } > 0.

The hypothesis says ρ_Λ is "always comparable" to ρ_M, but that only holds for the r.m.s. size. It cannot hold history by history. The causal past at the present epoch has a 4-volume of about 10^240 in Planck units, so √V/10 is about 10^119. The model therefore gives nonzero probability to histories where dark energy outweighs matter by roughly 119 orders of magnitude. That probability is e^{-V}, which is astronomically small but not zero. Any data analysis that treats ρ_Λ/ρ_M as almost surely O(1) assumes more than the model delivers.

## How it follows from the hypothesis

1. Clause (1) holds almost everywhere, so the set of histories where ρ_Λ(k) ≠ α(N_k − V_k)/V_k has probability zero.
2. The Poisson sprinkling law, applied to the all-zero cylinder, gives the "empty causal past" event {ω_i = 0 for all i ≤ k} probability ∏ e^{-ΔV_i} > 0. This uses poisL r 0 = e^{-r} > 0.
3. On that event the count of spacetime atoms is N_k = 0. Wherever clause (1) also holds, ρ_Λ(k) = α(0 − V)/V = −α, so |ρ_Λ(k)| = |α|.
4. Clause (2), ρ_M²/100 ≤ α²/V, gives (ρ_M√V/10)² = ρ_M²V/100 ≤ α² = |α|². Both sides are nonnegative, so ρ_M√V/10 ≤ |α|.
5. So the empty-past event is contained in the target event together with the null set from step 1. Monotonicity and subadditivity of the measure then give 0 < P(empty past) ≤ P(target) + 0.

## Why the hypothesis is needed

Without the Sorkin mechanism, nothing ties ρ_Λ to the atom count or to the scale ρ_M√V. In the world `W0` (same FRW history, same Poisson law, ρ_Λ ≡ 0), the threshold ρ_M√V/10 is strictly positive, so the target event is empty at every epoch and `Result` fails. The proof uses clause (1), which makes ρ_Λ the scaled Poisson fluctuation, and clause (2), which fixes the coupling at |α| ≈ ρ_M√V. Together with the Poisson law, these turn an r.m.s. statement into a positive-probability excursion of size √V in the ratio ρ_Λ/ρ_M.

```lean
open MeasureTheory

/-- At every epoch, with positive probability, the dark energy is at least `√V / 10`
times the ambient density. -/
def Result (w : World) : Prop :=
  ∀ k : ℕ, 0 < w.P {ω | w.rhoM k * Real.sqrt (w.V k) / 10 ≤ |w.rhoL k ω|}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** `Result` says: for every k, P{ρ_M(k)·√V_k/10 ≤ |ρ_Λ(k)|} > 0. The English claim says the same, that at every epoch there is positive probability that |ρ_Λ| ≥ ρ_M√V/10. The title "no almost-sure bound" is a fair reading at that threshold. The other remarks (V ~ 10^240, probability ≈ e^{-V}, the warning about data analyses) are commentary that Lean did not check, not part of the claim. They are roughly right: the all-zero cylinder has probability ∏e^{-ΔV_i} = e^{-V_k}.
- **FROM_WILD.** The argument has three steps, and none needs the physics of the hypothesis:
  - A Poisson(V) count equals 0 with probability e^{-V} > 0. This is basic probability and comes from the `law` modelling assumption, not the wild idea.
  - On the event N = 0, clause (1) gives ρ_Λ = −α, by plugging into the formula.
  - Clause (2) is a normalisation, α² ≥ ρ_M²V/100, so |α| ≥ ρ_M√V/10. This is a rearrangement of the bound.

  The "excursion of size √V" just restates that a variable normalised by its standard deviation 1/√V can move by V/√V = √V standard deviations when N jumps to 0. That holds for any rescaled Poisson count and is unrelated to dark energy, causal sets or the coincidence problem. The hypothesis is used only through its formula and its normalisation. Physically the result is empty:
  - the probability is e^{-10^240};
  - a history with no causal-set elements in its past has no observer, so ρ_Λ/ρ_M is meaningless there;
  - Sorkin's own model only says "comparable" about the r.m.s. (stochastic) size, which the hypothesis itself states in clause (2), so this attacks a straw man.

  Changing the threshold to √V/10 does not make it new.
- **Weaknesses in the formalisation.** The constant α together with clause (2) only works because V·ρ_M² is constant under the FRW scaling. That is a feature of the model setup, not an insight. The `W0` counterexample only shows that a "dark energy" set to zero never crosses a positive threshold, which is trivial.
- **NOVELTY.** Searching for "Sorkin fluctuating cosmological constant Poisson fluctuation large deviation tail probability" found the standard 1/√V papers and the CMB constraint papers. None discusses the Poisson zero-count tail, because it is too obvious to publish, not because it is a new result.
- **Verdict: not worth keeping.** It is a trivial Poisson-tail fact dressed up in the model's notation.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin, astro-ph/0209274](https://arxiv.org/pdf/astro-ph/0209274v1.pdf)
- [Sorkin, arXiv 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [ar5iv version of 0710.1675](https://ar5iv.labs.arxiv.org/html/0710.1675)
- [web3.arxiv.org copy of 0710.1675](https://web3.arxiv.org/pdf/0710.1675)
- [A Strong Constraint on Ever-Present Lambda, gr-qc/0612128](https://arxiv.org/pdf/gr-qc/0612128)
- [gr-qc/0406005](https://arxiv.org/pdf/gr-qc/0406005v1)
- [arXiv 0904.1057](https://arxiv.org/pdf/0904.1057v3)
- [pdf.arxiv.org copy of 0904.1057](https://pdf.arxiv.org/pdf/0904.1057)
- [arXiv 1210.2589](https://pdf.arxiv.org/pdf/1210.2589)
- [A small but nonzero cosmological constant, hep-th/9911102](https://arxiv.org/pdf/hep-th/9911102)
