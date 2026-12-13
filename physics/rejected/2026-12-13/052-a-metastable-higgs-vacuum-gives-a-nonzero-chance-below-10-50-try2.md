# A metastable Higgs vacuum gives a nonzero chance below 10^-500 that the universe would already have decayed, and its bubble walls never stop accelerating

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-gives-a-nonzero-chance-below-10-50-try2.lean](052-a-metastable-higgs-vacuum-gives-a-nonzero-chance-below-10-50-try2.lean)

## Result
Let T₀ = 1.38 × 10^10 yr be the age of the universe. By the Poisson survival law, the chance that no true-vacuum bubble has nucleated in a past light-cone four-volume of about T⁴ is exp(−Γ T⁴). Under the hypothesis, the probability that our vacuum would already have decayed is p = 1 − exp(−Γ T₀⁴), and it satisfies

  0 < p < 10^-500 (written in Lean as 1/(10^100)^5).

So decay is a real possibility. Even so, the fact that we have survived this long is not evidence against metastability: with a lifetime of about 10^139 yr, the chance that the universe would already have been erased is below 10^-500.

The result also says something about bubble walls. Once a bubble nucleates, its wall never settles at a terminal speed. For every time t there is a later time t' at which the wall moves strictly faster.

## How it follows from the hypothesis
1. The hypothesis gives Γ τ⁴ = 1 and τ ≥ 10^138, so (10^138)⁴ ≤ τ⁴. For any base X, (X^138)⁴ = (X^100)^5 · X^44 · X^8 (`exposure_base`, by `ring`).
2. Let x = Γ T₀⁴. Then x · τ⁴ = (Γ τ⁴) T₀⁴ = T₀⁴, and T₀⁴ ≤ 10^44 (`ageU_pow`).
3. Write B = (10^100)^5, C = 10^44 and D = 10^8. Steps 1 and 2 give x · (B · C · D) ≤ C. Dividing by C > 0 gives x · B · D ≤ 1. Since D > 1, this forces x · B < 1, so x < 1/B. The lemma `key_ineq` proves this for arbitrary reals. `exposure_abstract` combines the steps, `exposure_base` applies them to an arbitrary base X > 1, and `exposure_small` takes X = 10.
4. From 1 − x ≤ exp(−x) (`Real.add_one_le_exp`) we get p ≤ x < 10^-500 (`prob_le`).
5. The hypothesis says Γ > 0, and T₀ > 0, so x > 0. Then exp(−x) < exp(0) = 1, which gives p > 0 (`prob_pos`).
6. For the wall: causality gives wallSpeed t < 1, and the hypothesis gives wallSpeed → 1. So eventually wallSpeed s > wallSpeed t. Combining this with "eventually s > t" gives the later time t' (`wall_keeps_accelerating`).

## Why the hypothesis is needed
Take a world with the same potential and wall but Γ = 0, so nothing tunnels. Then p = 1 − exp(0) = 0, and the strict lower bound fails. Each part of the result depends on a different part of the hypothesis:
- The positive probability comes from the claim that the vacuum decays (Γ > 0).
- The 10^-500 upper bound comes from the claimed lifetime of about 10^139 yr. With Γ = 1 yr⁻⁴, p would be essentially 1.
- "Never stops accelerating" comes from the claim that the wall speed tends to c. A wall moving at a constant subluminal speed is never faster at a later time.

```lean
/-- Age of the universe, in years (1.38 × 10^10). -/
def ageOfUniverse : ℝ := 138 * 10 ^ 8

/-- Probability that at least one true-vacuum bubble has nucleated in a past light-cone
four-volume of about `T^4`, given the nucleation rate `Γ` (Poisson survival law). -/
def priorDecayProb (w : World) (T : ℝ) : ℝ := 1 - Real.exp (-(w.Γ * T ^ 4))

/-- The universe's decay so far is possible but had probability below 10^-500
(written as 1/(10^100)^5), and the bubble wall never attains a terminal speed:
at every moment it is later strictly faster. -/
def Result (w : World) : Prop :=
  0 < priorDecayProb w ageOfUniverse ∧
  priorDecayProb w ageOfUniverse < 1 / ((10 : ℝ) ^ 100) ^ 5 ∧
  ∀ t : ℝ, ∃ t' > t, w.wallSpeed t < w.wallSpeed t'
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** The headline says the bubble walls "never stop accelerating." The Lean `Result` only proves `∀ t, ∃ t' > t, wallSpeed t < wallSpeed t'`, which means the wall never settles at a top speed. That is weaker. The speed is not shown to increase steadily, and its derivative is not shown to stay positive. A speed that wobbles, slowing down and speeding up again while drifting toward 1, satisfies `Result` but is not "always accelerating." The body text ("never settles at a terminal speed") does describe `Result` correctly, but the headline claims more than was proved. The probability part, 0 < p < 10^-500, matches.

**2. FROM_WILD: NO.** Each part of `Result` is a one-step consequence of a number or limit that the hypothesis already states:
- **The 10^-500 bound:** the hypothesis sets Γτ⁴ = 1 with τ ≥ 10^138. Then p ≤ ΓT₀⁴ = (T₀/τ)⁴ ≲ (10^10.14/10^138)⁴ ≈ 10^-511. This is arithmetic on the claimed lifetime plus 1 − e^(−x) ≤ x. It is the claimed lifetime restated as a probability, not a new physical consequence.
- **p > 0:** this is just Γ > 0 from the hypothesis, plus the fact that exp is strictly monotone.
- **The wall part:** it follows only from "speed → 1" in the hypothesis together with "speed < 1" from the causality modelling assumption. Any function that approaches its supremum without reaching it behaves this way. Nothing about Higgs physics, the potential V, or tunnelling is used.

So the hypothesis is used only as numbers to plug in, the wild part (metastability) adds nothing beyond its stated figures, and the result restates them.

Extra physics concerns:
- (a) As I remember the source paper, Andreassen–Frost–Schwartz (arXiv:1707.08124) give a lifetime of about 10^161 yr (95% range roughly 10^65 to 10^1383 yr), not 10^139 yr. I didn't open the paper to check, so this needs confirming. If my memory is right, the "about 10^139 years" figure is attributed to the wrong source.
- (b) The 10^-500 bound comes only from the narrow window 10^138 ≤ τ ≤ 10^140. The paper's own uncertainty spans about 1300 orders of magnitude, so the specific bound has no robustness.
- (c) The wall result says nothing physical. In the thin-wall/Coleman–De Luccia picture the wall speed approaches c as t → ∞, so the "never stops accelerating" content is already the textbook statement that was put into the hypothesis.

**3. NOVELTY: KNOWN.** That vacuum decay is negligible over the age of the universe is a standard line in the literature. For example, a review in my search says the decay takes much longer than the age of the Universe (τ ≫ 10^100 yr), so the vacuum "can be considered stable for most practical purposes." The bound (T₀/τ)⁴ is the routine estimate behind that statement. That the bubble wall approaches light speed is textbook (Coleman 1977, Coleman–De Luccia 1980).

Search: "Higgs vacuum metastability probability universe already decayed negligible age of universe lifetime 10^139 years". It found no source stating the exact 10^-500 figure. That is not novelty: the figure only reflects the chosen τ window.

Sources:
- [Andreassen, Frost, Schwartz 2017, arXiv:1707.08124](https://arxiv.org/abs/1707.08124)
- [The Higgs Boson at LHC and the Vacuum Stability of the Standard Model](https://arxiv.org/pdf/1511.03651)
- [The Fate of the Higgs Vacuum](https://arxiv.org/pdf/1611.04935)
- [A universe born in a metastable false vacuum state needs not die](https://arxiv.org/pdf/2207.10965)
- [Stability, Higgs Boson Mass and New Physics](https://arxiv.org/pdf/1307.5193)
- [Scientific American: How the Higgs Boson Might Spell Doom for the Universe](https://www.scientificamerican.com/article/how-the-higgs-boson-might-spell-doom-for-the-universe/)

**Verdict: don't keep it.**
