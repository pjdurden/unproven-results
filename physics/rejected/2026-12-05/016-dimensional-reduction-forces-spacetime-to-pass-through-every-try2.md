# Dimensional reduction forces spacetime to pass through every intermediate spectral dimension, including exactly three

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [016-dimensional-reduction-forces-spacetime-to-pass-through-every-try2.lean](016-dimensional-reduction-forces-spacetime-to-pass-through-every-try2.lean)

## Result
Take any value c strictly between 2 and 4. There is a diffusion scale σ > 0 at which the spectral dimension equals c exactly. For example, some scale has spectral dimension exactly 3.

This does not follow from continuity. The `World` structure only requires `P` to be differentiable, so `P'` can be discontinuous, and so can `d_S` itself. The proof uses Darboux's theorem instead: a derivative takes every value between any two of its values, whether or not it is continuous. The result needs both limits. The ultraviolet limit 2 and the infrared limit 4 together make the dimension run through the whole interval (2, 4).

## How it follows from the hypothesis
1. Fix c with 2 < c < 4. Define the tilted log return probability g(σ) = log P(σ) + (c/2) log σ on σ > 0. Its derivative is g'(σ) = P'(σ)/P(σ) + c/(2σ), by the chain rule for log with P > 0.
2. Rewrite this as g'(σ) = (c − d_S(σ)) / (2σ). So g' is positive where the dimension is below c, negative where it is above c, and zero exactly where d_S(σ) = c.
3. The hypothesis says d_S → 2 < c as σ → 0⁺. So there is a scale a > 0 with d_S(a) < c, which gives g'(a) > 0.
4. The infrared assumption `ir_four` says d_S → 4 > c as σ → ∞. So there is a scale b > a with d_S(b) > c, which gives g'(b) < 0.
5. g has derivative g' at every point of [a, b]. By Darboux's theorem, g' takes the value 0 at some σ in (a, b). This holds even though g' need not be continuous.
6. At that σ > 0, step 2 gives c − d_S(σ) = 0, so d_S(σ) = c.

## Why the hypothesis is needed
In the classical world `w2`, where P(σ) = σ⁻², the spectral dimension is exactly 4 at every scale. That world satisfies every assumption of `World`, including `ir_four`, but no scale has spectral dimension 3. So `Result` fails there. Step 3 is the only place the short-distance value enters. Without a short-distance value below c, the derivative g' never becomes positive and Darboux gives nothing.

```lean
/-- Log-derivative of the tilted return probability `σ^(c/2) P(σ)`. -/
def logSlope (w : World) (c x : ℝ) : ℝ := w.P' x / w.P x + c / 2 * x⁻¹

/-- The tilted log return probability `log P(σ) + (c/2) log σ`. -/
def tilt (w : World) (c x : ℝ) : ℝ := Real.log (w.P x) + c / 2 * Real.log x

/-- Every spectral dimension strictly between 2 and 4 is realised exactly at some scale. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 → ∃ σ : ℝ, 0 < σ ∧ specDim w σ = c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says that every c in (2, 4), including 3, is reached exactly at some σ > 0. That is exactly what `Result` says, and the English adds nothing beyond it. The remark that continuity is not enough is correct for this `World`, since only differentiability of P is assumed.
- **FROM_WILD.** The result is the intermediate value property (Darboux's theorem) applied to the log-derivative between the two limits, and nothing more.
  - The proof uses the hypothesis only to get one scale a where d_S(a) < c. Any short-distance behaviour that drops below c once would give the same result, so the specific claim that the dimension falls to 2 does almost no work. The claimed conclusion also reaches only down to 2 because 2 is the limit the hypothesis supplies.
  - It is true that `w2` shows the result fails without the hypothesis. But that holds for any statement that needs the dimension to differ from 4 somewhere. It does not show the wild physics is doing real work.
  - The physics content is nil. If the effective dimension flows from 2 to 4, it passes through 3. Using Darboux instead of the plain intermediate value theorem only patches a regularity gap that the formal model created. A real heat-kernel trace is smooth (analytic in σ), so d_S is continuous there.
- **NOVELTY.** Known. In the literature, the spectral dimension is routinely shown as a continuous curve from about 2 in the ultraviolet to about 4 in the infrared, and such a curve passes through every value in between:
  - CDT numerics: [arXiv:1406.4531](https://arxiv.org/pdf/1406.4531) and [arXiv:2301.06068](https://arxiv.org/pdf/2301.06068)
  - A survey that collects this 2-to-4 picture across several approaches: [PRD 86, 044021](https://pure.mpg.de/pubman/item/item_1462129_3/component/file_1711825/PRD86_044021.pdf) / [ar5iv 1204.2550](https://ar5iv.arxiv.org/html/1204.2550)
  - A closed-form flow profile: [arXiv:1202.3151](https://arxiv.org/pdf/1202.3151)
  - Search run: "spectral dimension flows continuously from 2 to 4 intermediate values Darboux heat kernel return probability." It found no paper that states this as a theorem, because it is treated as obvious.

**Verdict:** don't keep it. It is a trivial corollary of the hypothesis and has no new physics content.
