# Everpresent Λ can exceed matter by any factor, in one fixed sign, over any finite stretch of history

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [060-everpresent-can-exceed-matter-by-any-factor-in-one-fixed-sig-try2.lean](060-everpresent-can-exceed-matter-by-any-factor-in-one-fixed-sig-try2.lean)

## Result
There is a fixed sign s = ±1 with the following property. For every epoch k and every factor M, a set of histories of positive probability has

s · ρ_Λ(j) > M · ρ_M(j) at every epoch j = 0, 1, …, k.

In words: dark energy can dominate the ambient density by any chosen factor, and keep doing so for any chosen finite stretch of cosmic history, with positive probability. Clause (2) of the hypothesis says dark energy is "always comparable" to matter. This result shows that holds only for the r.m.s. size, not history by history. No almost-sure bound of the form |ρ_Λ| ≤ M·ρ_M holds over any run of epochs. The fixed sign s is the sign of the coupling α.

## How it follows from the hypothesis
1. From the hypothesis, take the coupling α ≠ 0 and the almost-sure identity ρ_Λ(j) = α(N_j − V_j)/V_j at each epoch. Because there are countably many epochs, these combine (`ae_all_iff`) into one full-measure set on which the identity holds at all epochs at once.
2. Set s = sign(α), so c = sα > 0. On that set, s·ρ_Λ(j) = c(N_j − V_j)/V_j.
3. Inequality lemma (`ineq_c`): if V > 0, c > 0 and n > V + MρV/c, then Mρ < c(n − V)/V.
4. Pick one natural number n larger than Σ_{j≤k} |V_j + M ρ_M(j) V_j / c| (Archimedean property). Then n is above the threshold from step 3 for every j ≤ k (`Finset.single_le_sum`, `le_abs_self`).
5. Take the "spike" cylinder: n atoms in the first shell and none in shells 1 to k. Along any such history, the count N_j = cnt j equals n for every j ≤ k. This is proved by induction with `cnt_succ`: the causal pasts are nested, so the early atoms stay in every later past.
6. Shell volumes are positive (`dVw_pos`, from V_0 > 0 and V growing). So each Poisson factor is positive, and by the `law` field the cylinder has positive probability.
7. Up to a null set, the cylinder lies inside the target event (`measure_mono_ae` with step 1, then steps 3 to 5). So the target event has positive probability.

## Why the hypothesis is needed
Take the world W0. It has the same FRW background and the same Poisson sprinkling law, but ρ_Λ ≡ 0. At k = 0 and M = 0 the event {0 < s·0} is empty for either sign, so the Result fails. What makes the Result true is the claim itself: dark energy is a fixed nonzero multiple of the relative Poisson fluctuation of the atom count in the causal past. Two things combine. Poisson counts have unbounded support, so one shell can hold arbitrarily many atoms. And the pasts are nested, so a large early count carries forward into every later epoch.

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (k : ℕ) (M : ℝ),
    0 < w.P {ω | ∀ j ≤ k, M * w.rhoM j < s * w.rhoL j ω}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English headline and the "## Result" paragraph say the same thing as the Lean `Result`: there is a fixed sign s, and for every k and M the event "s·ρ_Λ(j) > M·ρ_M(j) for all j ≤ k" has positive probability. Two extra remarks go slightly past what `Result` states, but both are harmless. The no-almost-sure-bound remark is an immediate corollary. The line "s is the sign of α" describes how s is chosen in the proof; `Result` itself does not mention α. Taken strictly, it matches.
- **FROM_WILD.** The proof uses only clause (1), "ρ_Λ = α·(N−V)/V". Clauses (2) and (3) are never used. Once ρ_Λ is a nonzero multiple of a Poisson count, the Result comes from two things:
  - Poisson laws have unbounded support, so a cylinder with one huge shell count has positive probability.
  - The pasts are nested by construction, through the `cnt` sum. That is a modelling assumption built into `World`, not part of the hypothesis.

  So this is standard probability ("an unbounded-support random variable exceeds any threshold with positive probability") applied to a definition. The hypothesis is used only to substitute a formula.

  Physically the result says nothing. The spike event has probability around e^{−V}, with V ≈ 10^240 in Planck units today. "Positive probability" is the wrong measure of what is plausible here. It is also already known that clause (2)'s "comparable" means comparable in r.m.s. size, not path by path; ADGS model Λ as a random variable with spread ~1/√V. So the "rms but not pathwise" point is a misreading of the hypothesis, not a finding.

  The W0 countermodel (ρ_Λ ≡ 0) shows only that some link between ρ_Λ and the count is needed. It does not show that anything specific to the hypothesis is doing the work.
- **NOVELTY.** One search turned up the ADGS paper, Sorkin's reviews, Zwane–Afshordi–Sorkin, and Barrow's strong constraint (gr-qc/0612128). None of them states this positive-probability-domination result. That is probably because it is too trivial to write down, and the literature already treats Λ as a stochastic variable with tails.
- **Verdict: not worth keeping.** It is a trivial consequence of Poisson tails, physically empty, and it frames an r.m.s. statement as if it were refuted.

Sources:
- [Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [ar5iv Everpresent Λ](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274)
- [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
- [Sorkin, 0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Zwane–Afshordi–Sorkin, 1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
- [2304.03819](https://arxiv.org/html/2304.03819v2)
- [Out of Nowhere, 2009.02951](https://arxiv.org/pdf/2009.02951)
