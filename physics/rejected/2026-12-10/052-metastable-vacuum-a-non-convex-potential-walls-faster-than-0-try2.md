# Metastable vacuum: a non-convex potential, walls faster than 0.99c, and a decay that is rare below 10^138 years but certain by 10^140 years

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [052-metastable-vacuum-a-non-convex-potential-walls-faster-than-0-try2.lean](052-metastable-vacuum-a-non-convex-potential-walls-faster-than-0-try2.lean)

## Result
If the Hypothesis holds for a World, then all four of these statements hold:

1. The Higgs effective potential `V` is not convex on the real line.
2. Some time after a bubble nucleates, its wall moves faster than 99% of the speed of light, and it stays faster from then on.
3. Take any four-volume of size `T^4`, with `T` in years. The expected number of nucleated bubbles, `Γ T^4`, is at most `(T / 10^138)^4`. For the age of the Universe this number is far below one, so it is no surprise that we have survived so far.
4. Take any four-volume with `T ≥ 10^140` years. The expected number of bubbles in it is at least 1, so over long enough times decay cannot be avoided.

## How it follows from the hypothesis
1. **Non-convexity.** Suppose `V` were convex on all of ℝ. Our vacuum `v` is a local minimum (`v_localMin`). On ℝ, a local minimum of a convex function is a global minimum (`IsMinOn.of_isLocalMin_of_convex_univ`), so `V v ≤ V φ` for every `φ`. But the Hypothesis gives a `φ` with `V φ < V v`, a contradiction.
2. **Near-luminal wall.** The Hypothesis says `wallSpeed t → 1`. Since `99/100 < 1`, the interval `(99/100, ∞)` is a neighbourhood of 1. So `wallSpeed t` lies in it for all large `t`.
3. **Rare so far.** The lemma `pow4_le` shows that `0 ≤ a ≤ b` implies `a^4 ≤ b^4`. The lemma `rare_bound` assumes a lower bound `10^n ≤ τ` on the lifetime, for any `n`. That gives `(10^n)^4 ≤ τ^4`. Then `Γ T^4 (10^n)^4 ≤ Γ T^4 τ^4 = T^4`, which means `Γ T^4 ≤ (T/10^n)^4`. We use it with `n = 138`.
4. **Certain eventually.** The lemma `certain_bound` takes an upper bound `C` on the lifetime. From `τ ≤ C ≤ T` we get `τ^4 ≤ T^4`. Since `Γ ≥ 0`, this gives `1 = Γ τ^4 ≤ Γ T^4`. We use it with `C = 10^140`.

## Why the hypothesis is needed
Take the toy potential with `Γ = 0` and a wall that never moves (`wallSpeed = 0`). This satisfies every axiom of `World`. But the wall never goes faster than 0.99c, so statement 2 fails. Statement 4 also fails, because the expected bubble count is always 0. So the result depends on the wild content: decay actually happens, the wall approaches light speed, and the lifetime lies in the stated window.

```lean
/-- Metastability consequences: non-convex potential, wall eventually faster than 0.99 c,
expected bubble count in a four-volume `T^4` at most `(T/10^138)^4`, and at least one
expected bubble once `T ≥ 10^140` years. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  Filter.Eventually (fun t => (99 / 100 : ℝ) < w.wallSpeed t) Filter.atTop ∧
  (∀ T : ℝ, 0 ≤ T → w.Γ * T ^ 4 ≤ (T / (10 : ℝ) ^ 138) ^ 4) ∧
  (∀ T : ℝ, (10 : ℝ) ^ 140 ≤ T → 1 ≤ w.Γ * T ^ 4)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** Clauses 1 and 2 of the English match the Lean. Clause 3 ("at most (T/10^138)^4") is accurate, but "for the age of the Universe this number is far below one" is extra commentary, not part of Result. Clause 4 overclaims. Result says only that the expected bubble count Γ·T⁴ is at least 1 when T ≥ 10^140. An expectation of 1 or more does not mean decay is "certain" or "cannot be avoided." For a Poisson process with mean 1, the chance of no bubble is still about 37%. So the title's "certain by 10^140 years" says more than the Lean does.

**FROM_WILD.** Each part of Result just unpacks the Hypothesis with trivial math:
- (1) A convex function on ℝ has no local minimum that isn't global. So non-convexity follows directly from `v_localMin` plus the Hypothesis's "∃φ, V φ < V v". It is a restatement of "there is a lower state."
- (2) A function tending to 1 is eventually above 0.99. This is the definition of a limit applied to the clause `wallSpeed → 1`, which is assumed outright.
- (3) and (4) are one-line algebra on the definition Γτ⁴ = 1 with 10^138 ≤ τ ≤ 10^140. They turn the lifetime window back into bounds on Γ.

No physics is derived. The wild content (metastability, the 10^139-year lifetime, luminal walls) is put in as an assumption and comes back out in a slightly different form. The "why the hypothesis is needed" counterexample only shows that Result is not a tautology of World. It does not show any real inference. The `sat` model is a toy quartic with Γ picked to make the numbers work, which is also only decorative.

**NOVELTY.** The paper this is based on, Andreassen, Frost and Schwartz (arXiv:1707.08124, PRD 97, 056006), gives the SM lifetime as about 10^139 years and the 95% lower bound as 10^58 years. That bubble walls approach c is standard Coleman–De Luccia lore. Result adds nothing beyond restating these. One more point: the Lean takes "within one order of magnitude" of 10^139 as a sharp window. The paper's actual uncertainty runs from 10^58 years upward over many orders of magnitude, so the formalization's 10^138–10^140 window misstates how precise the published number is.

Searched: "Andreassen Frost Schwartz scale invariant instantons electroweak vacuum lifetime 10^139 years bubble wall speed of light". The search turned up nothing on the wall-speed part, which rests on standard theory, not on this paper.

Verdict: not worth keeping. It is a trivial unpacking of an assumed hypothesis, and the English oversells clause 4.

Sources:
- [arXiv:1707.08124](https://arxiv.org/abs/1707.08124v2)
- [Harvard HETG: The Complete Lifetime of the Standard Model](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
- [PRD 97, 056006](https://link.aps.org/doi/10.1103/PhysRevD.97.056006)
