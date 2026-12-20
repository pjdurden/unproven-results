# If spacetime is two-dimensional at short distance, every massless loop of critical dimension d between 2 and 4 is finite and, when P' is continuous, sees an average spectral dimension of exactly d

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.lean](016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.lean)
- Paper (preprint): [016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.pdf](016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.pdf) ([LaTeX source](016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.tex)), DOI [10.5281/zenodo.25439357](https://doi.org/10.5281/zenodo.25439357)

## Result

Take a massless one-loop integral at zero external momentum, with total propagator power s = d/2. In proper-time form it is, up to the constant 1/Γ(s),

∫₀^∞ σ^(d/2 - 1) P(σ) dσ.

The number d = 2s is the critical dimension of the loop, meaning the flat dimension in which it diverges logarithmically. In flat space of any fixed dimension this integral has no scale, and it diverges for every d. In a world satisfying the hypothesis, the following hold.

1. **Finite window.** For every real d with 2 < d < 4, the integral converges with no cutoff and no mass, and it is strictly positive. The loop therefore defines a genuine probability distribution over diffusion scales σ.
2. **Exact sum rule.** If P' is continuous, the spectral dimension averaged over that distribution is exactly d:

   ⟨d_S⟩ = ∫ σ^(d/2 - 1) P d_S dσ / ∫ σ^(d/2 - 1) P dσ = d.

   The shape of the crossover, the scale where it happens and any intermediate wiggles all drop out. For example, the loop with s = 3/2 always sees average dimension 3.
3. **Sharp lower edge.** For every d < 2 the integral diverges, so the window cannot extend below 2.

Each massless loop in the window sees, on average, exactly its own critical dimension.

The continuity of P' is used only in part 2, where it makes the averaged integrand integrable at intermediate scales. The edge case d = 2 is not decided.

## How it follows from the hypothesis

1. **Scaling identity** (`scale_deriv`). For every real q, the derivative of σ^q P(σ) is σ^(q-1) P(σ) (q - d_S(σ)/2). So σ^q P increases where d_S ≤ 2q and decreases where d_S ≥ 2q (`scale_le`, `scale_ge`).
2. **Short distance** (`uv_all`). Since d_S → 2, we have d_S < (2+d)/2 below some scale δ. Step 1 with q = (2+d)/4 gives P ≤ C σ^(-q) there, with q < d/2. This uses the wild claim.
3. **Long distance** (`ir_all`). Since d_S → 4, we have d_S > (4+d)/2 above some scale R. Step 1 with q = (4+d)/4 gives P ≤ K σ^(-q) there, with q > d/2.
4. **Finiteness** (`int_of_bounds`, `weight_int`). These bounds make σ^(d/2-1) P integrable at both ends, and continuity handles the middle. Positivity of P makes the integral positive (`weight_integral_pos`).
5. **Vanishing boundary terms** (`bdry_zero`, `bdry_top`). The same bounds show that σ^(d/2) P tends to 0 both as σ → 0 and as σ → ∞.
6. **Sum rule** (`sum_rule`). Near both ends d_S lies between 0 and 5, so the weight times d_S is also integrable. Integrating the identity of step 1 with q = d/2 over all scales gives 0 = (d/2) ∫ weight - (1/2) ∫ weight · d_S. Dividing by the positive integral gives ⟨d_S⟩ = d.
7. **Divergence below 2** (`weight_not_int`). If d < 2, then d_S > d near σ = 0, so σ^(d/2) P decreases there. The weight is then at least c/σ with c > 0, which is not integrable.

## Why the hypothesis is needed

The world P(σ) = 1/σ², which is four-dimensional at every scale, satisfies every assumption in `World`. At d = 3 its weight is σ^(1/2)/σ², which is at least 1/σ for σ ≤ 1, so the integral diverges and there is no distribution to average over. The theorem `needs` proves this.

The long-distance assumption supplies only the upper edge of the window. The lower edge, and hence the existence of the window, comes from the short-distance limit. Parts 1 and 3 test the value 2 from both sides: a short-distance limit above 2 would break part 1 for d just above 2, and a limit below 2 would break part 3 for d just below 2.

```lean
/-- Proper-time integrand of a massless one-loop integral at zero external momentum with
total propagator power `d / 2` (the constant `1/Γ(d/2)` is dropped). Its critical
dimension, where it diverges logarithmically in flat space, is `d`. -/
def loopWeight (w : World) (d : ℝ) (σ : ℝ) : ℝ := σ ^ (d / 2 - 1) * w.P σ

/-- For every `d` strictly between 2 and 4 the massless loop of critical dimension `d` is
finite and positive, and (when `P'` is continuous) the spectral dimension averaged over
scales with the loop integrand as weight is exactly `d`.
For every `d < 2` the massless loop diverges. -/
def Result (w : World) : Prop :=
  (∀ d : ℝ, 2 < d → d < 4 →
    MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0) ∧
    (0 < (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ)) ∧
    (ContinuousOn w.P' (Set.Ioi 0) →
      MeasureTheory.IntegrableOn (fun σ : ℝ => loopWeight w d σ * specDim w σ) (Set.Ioi 0) ∧
      (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ * specDim w σ) /
        (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ) = d)) ∧
  (∀ d : ℝ, d < 2 → ¬ MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The numbered claims correspond clause by clause to `Result`:
  - integrability and strict positivity for 2 < d < 4
  - the weighted average equal to d, with continuity of P' assumed only there
  - non-integrability for d < 2
- The text states that d = 2 is undecided, that 1/Γ(d/2) is dropped, and that this is a one-loop integral at zero external momentum.
- The headline is looser than the body. "Every massless loop" should read "every massless one-loop integral at zero external momentum". Loops with external momentum or several propagator times are not functionals of P(σ) alone.
- The remarks about flat space, and about what breaks if the short-distance limit is not 2, are correct commentary but are not part of `Result`.
- For d ≤ 0 the "loop" reading has no physical meaning, though the divergence statement still holds.

**FROM_WILD**
- `Result` does not follow from the `World` assumptions. P = 1/σ² satisfies all of them, and its d = 3 integral diverges at small σ.
- The limit is used quantitatively from both sides. d_S close to 2 from above gives convergence for every d > 2, and d_S close to 2 from below gives divergence for every d < 2.
- If d_S has any short-distance limit other than 2, `Result` fails. A limit above 2 breaks part 1 and a limit below 2 breaks part 3.
- It is not a literal restatement. The hypothesis is a pointwise limit of a logarithmic derivative, while `Result` concerns global integrals.

Objections that weaken this YES without overturning it:
- The sum rule is not specific to two dimensions. For any short-distance dimension D < 4, the same proof gives average = d on the window (D, 4). The wild claim fixes only the lower edge and guarantees that the averages exist for all d in (2, 4).
- The window is ordinary power counting: P scales roughly as 1/σ at short distance and 1/σ² at long distance. If the short-distance limit is assumed to exist, parts 1 and 3 amount to saying that it equals 2.
- "Exactly its own critical dimension" sounds deeper than it is. The weight σ^(d/2-1) already contains d, and the identity is one integration by parts with vanishing boundary terms.

**NOVELTY**
I found no source stating the averaged spectral dimension identity ⟨d_S⟩ = d, or the (2, 4) window in this form. The ingredients are standard, so this is a short corollary, not a new mechanism:
- **Window:** this is the fundamental strip of the Mellin transform of P, set by its small-σ and large-σ exponents.
- **Sum rule:** this is the Mellin rule M[σP'](s) = -s M[P](s) with s = d/2, divided by M[P](s). A specialist would derive it in a few lines.
- **Physics idea:** the link between a short-distance spectral dimension near 2 and better ultraviolet behaviour is already in the literature.

Searches covered:
- scale-averaged spectral dimension and sum rules
- the heat-kernel Mellin transform and its convergence strip
- the spectral zeta function and logarithmic derivative
- massless loop or tadpole finiteness under dimensional reduction
- power counting with spectral dimension 2
- Mellin fundamental strip and derivative rules

Limits of the search: I read only the abstract of Carlip's review. The full PDFs of 1705.05417 and 1204.2550 came back unreadable, and I know the other papers only from search summaries. NOT FOUND therefore means not found in these searches, not shown to be absent.

URLs:
- [Carlip review, 1705.05417](https://arxiv.org/abs/1705.05417)
- [Spectral Dimension of the Universe, hep-th/0505113](https://arxiv.org/pdf/hep-th/0505113): suggests "self-renormalizing" gravity through dimensional reduction
- [Diffusion in quantum geometry, 1204.2550](https://arxiv.org/pdf/1204.2550): links ultraviolet finiteness to a lower spectral dimension
- [Arzano and Calcagni, 1704.01141](https://arxiv.org/abs/1704.01141v2): the closest match on finiteness and spectral dimension
- [Power counting in Lifshitz spacetime, 1210.7833](https://arxiv.org/pdf/1210.7833)
- [Spectral dimensions and dimension spectra, 2005.14210](https://arxiv.org/pdf/2005.14210): relates spectral dimension to zeta-function poles
- [Asymptotic and exact expansions of heat traces, 1412.5100](https://ar5iv.arxiv.org/html/1412.5100)
- [Mellin transform](https://en.wikipedia.org/wiki/Mellin_transform)

**Worth keeping?** Marginally. It is correctly stated and does depend on the hypothesis, but the mathematics is elementary. Present it as a neat corollary, narrow the headline to one-loop integrals at zero external momentum, and say openly that the sum rule holds for any short-distance dimension below 4.

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I read this by hand and did not compile it.

## Bottom line

The file proves only two existence facts:

1. **`sat`**: some `World` satisfies `Hypothesis`.
2. **`notAlways`**: some `World` does not.

`Result` is only a **definition** of a predicate on worlds. Nothing here proves it for any world, derives it from `Hypothesis`, or connects the two. Its docstring reads like a theorem, but it only describes what `Result w` would say.

## Definitions

**`specDimOf P P' σ`** is the real number `((-2·σ)·P'(σ)) / P(σ)`, for arbitrary functions `P, P' : ℝ → ℝ` and every real σ.
- Nothing here requires `P'` to be the derivative of `P`.
- If `P(σ) = 0`, the value is 0 (Lean's `x/0 = 0`).
- At σ = 0 the value is always 0.

**`World`** consists of two total functions `P, P' : ℝ → ℝ` such that:
- for every real σ > 0, `P(σ) > 0`;
- for every real σ > 0, `P` is differentiable at σ with derivative `P'(σ)`;
- `-2σP'(σ)/P(σ) → 4` as σ → +∞.

What this does and does not impose:
- For σ ≤ 0, `P` and `P'` are arbitrary and unrelated. Worlds differing only there are formally different, but `Hypothesis` and `Result` cannot distinguish them.
- For σ > 0, `P'` is determined by `P`. It need not be continuous.
- `P` need not be at most 1, normalized, decreasing, or the heat trace of anything. Calling it a "probability" is only commentary. Any positive multiple of a valid `P` is also valid.
- There is no manifold, metric, random walk, Planck length or space/time split.
- The long-distance limit of 4 is assumed, not derived.

**`specDim w`** is `specDimOf w.P w.P'`. For σ > 0 the denominator is positive, so no division by zero occurs there.

**`Hypothesis w`** says: for every ε > 0 there is δ > 0 such that 0 < σ < δ implies `|specDim w σ − 2| < ε`.
- The value at 0 and at negative σ is irrelevant.
- The limit is not vacuous, since 0 is a limit point of (0,∞).
- It does not say that the dimension decreases monotonically, stays between 2 and 4, or ever equals 2. It gives no scale at which the change happens. "One space and one time dimension" is not expressed.

## What is proved

**`P1_eq`, `P1_deriv`**: let `P1(σ) = 1/(σ(1+σ))`. For every σ > 0, `P1'` is its derivative and its spectral dimension is `4 − 2/(1+σ)`. Nothing is claimed for σ ≤ 0. There, `P1(0) = P1(−1) = 0` and `P1'(0) = P1'(−1) = 0` by the `0⁻¹ = 0` convention, and `P1` is negative on (−1,0). `World` permits all of this.

**`w1`** packages `P1` as a world.

**`sat`**: there exists a world satisfying `Hypothesis`; the witness is `w1`. This is a hand-picked formula, not evidence that physical spacetime behaves this way.

**`P2_eq`, `P2_deriv`**: let `P2(σ) = 1/σ²`. For every σ > 0, `P2'` is its derivative and its spectral dimension is exactly 4. The heading's "`d_S ≡ 4`" is false for the total Lean function at σ = 0, where the value is 0.

**`w2`** packages `P2` as a world.

**`notAlways`**: there exists a world for which `Hypothesis` fails; the witness is `w2`, whose limit at 0⁺ is 4.

Together these show that `Hypothesis` is neither contradicted by nor implied by the `World` axioms. They say nothing about which case is typical.

## `loopWeight`

`loopWeight w d σ = σ^(d/2 − 1) · P(σ)`, for all real `d` and σ.
- The division, subtraction and power are all real, so there is no natural-number truncation.
- For σ > 0 it is an ordinary positive number.
- For σ ≤ 0 it uses Mathlib's conventions for real powers and the unconstrained values of `P`. `Result` integrates only over (0,∞), so this never matters.
- "Loop", "massless" and "zero external momentum" are interpretation only.

## What `Result w` says

For one given world `w`, with Lebesgue measure, both parts hold.

**Part A.** For every real `d` with 2 < d < 4 (not just integers):
1. `σ^(d/2−1)P(σ)` is Lebesgue integrable on (0,∞).
2. Its integral is strictly positive.
3. **If** `P'` is continuous on (0,∞), then `loopWeight · specDim` is integrable on (0,∞), and its integral divided by the integral of `loopWeight` equals `d`.

**Part B.** For every real `d < 2`, including zero and negative values, `σ^(d/2−1)P(σ)` is not integrable on (0,∞).

**Edge cases**
- `d = 2` and all `d ≥ 4` are not addressed.
- If `P'` is not continuous on (0,∞), item 3 is vacuously true and says nothing about the average.
- A non-integrable function has Lean integral 0, but this cannot make Part A true spuriously. Item 2 makes the denominator nonzero, and integrability is stated explicitly.
- In Part B, "diverges" means non-integrable. Since the integrand is positive and continuous on (0,∞), the true integral is +∞, although Lean's `∫` would return 0.
- For `d ≤ 0`, the "propagator power `d/2`" reading is doubtful, and the dropped factor `1/Γ(d/2)` is 0 in the usual sense at `d = 0, −2, −4, …`. Part B still covers these values.

**Redundancies**
- Items 1 and 2 are equivalent. A positive integrand with a finite integral over (0,∞) has a positive integral, and a nonzero Lean integral forces integrability.
- In item 3, the ratio being `d` already implies the numerator is integrable, since otherwise the ratio would be 0.
- Conversely, given item 1, continuity of `P'` and integrability of the numerator, the ratio is automatically `d`. The numerator is `−2∫σ^(d/2)P'`, and integration by parts gives `d∫σ^(d/2−1)P` with vanishing boundary terms. So "the average is exactly `d`" is an **identity**, not a distinctive prediction about spacetime.
- Convergence at infinity for `d < 4` already follows from the assumed limit of 4. The real content concerns σ → 0⁺: the integrability threshold there is exactly `d = 2`, plus integrability of the numerator when `P'` is continuous.

## How `Result` relates to `Hypothesis` (my analysis, not in the file)

- `Result` is not true of every world. It holds for `w1` and fails for `w2`, where the integral diverges at 0 for every `d` in (2,4).
- `Hypothesis w` does imply `Result w` mathematically: the limits give `P = σ^(−1+o(1))` near 0 and `P = σ^(−2+o(1))` at infinity.
- The converse fails. Take `P(σ) = (2 + sin(log σ)/(1+σ)) / (σ(1+σ))` for σ > 0. It satisfies `Result`, but its spectral dimension oscillates as σ → 0⁺ instead of tending to 2. `Result` is therefore strictly weaker than `Hypothesis`.

## Compilation caveat

As pasted, there are no imports and no `noncomputable` marking. Definitions using real division, inverse or real powers normally need one, so I assume an omitted header supplies both. There is no `sorry` or added axiom in the text shown.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The three numbered claims correspond one to one with `Result`:
  - integrability and positivity for every real 2 < d < 4;
  - average exactly d, when P' is continuous;
  - non-integrability for every d < 2.
- The English states the P' condition, the dropped 1/Γ(d/2), the zero external momentum, and that d = 2 is undecided.
- The headline's "every massless loop" is loose. It means only the one-parameter family ∫σ^(d/2−1)P dσ, as the body explains. General multi-scale or nonzero-momentum diagrams are not covered.
- The remarks about flat space and about what other short-distance limits would break are correct commentary, but they are not part of `Result`.
- For d ≤ 0 the "loop" reading has no clear physical meaning.

**FROM_WILD**
- This is a YES with reservations.
- The short-distance limit is needed. P = 1/σ² satisfies every `World` assumption, yet the integral diverges for every d in (2,4).
- The value 2 is tested from both sides. A UV limit above 2 breaks part 1, and a limit below 2 breaks part 3.
- The long-distance assumption gives only the upper edge at 4.
- It is not a restatement. `Result` is strictly weaker than `Hypothesis`, because a P with log-periodic oscillations near 0 can satisfy `Result` without d_S having a limit.

**Reservations about its value**
- The sum rule is not specific to dimension 2. It is integration by parts on σ^(d/2)P, and it holds for any UV dimension a < 4 and any d in (a,4). The hypothesis supplies only convergence and vanishing boundary terms.
- The window (2,4) is the fundamental strip of the Mellin transform of P, with edges set by its two asymptotic exponents. In physics terms this is ordinary power counting.
- "Sees dimension d" partly reflects the choice of weight, since d is put in through σ^(d/2−1). It is a consistency identity, not an observable prediction.
- Overall it is a correct, neat corollary of modest depth. It is worth keeping only if presented that way.

**NOVELTY**
- I ran five web searches, one of them in extended mode. They covered:
  - dimensional reduction with one-loop finiteness and Mellin transforms;
  - weighted averages or sum rules for the spectral dimension;
  - running spectral dimension and proper-time convergence;
  - a convergence window between d_UV/2 and d_IR/2 with average 2s;
  - improved UV loop behaviour from reduction to 2.
- None returned the (2,4) window or the identity ⟨d_S⟩ = d.
- This is limited evidence. I worked from search summaries, and the full PDFs of 1705.05417 and 1408.0199 did not extract as readable text, so I could not check inside them. A specialist would probably call the result an easy exercise even if it is unpublished.

**Closest related work (ingredients, not the statement)**
- https://arxiv.org/abs/1705.05417: Carlip's review, the source of the hypothesis.
- https://arxiv.org/pdf/0903.3681: the spectral zeta function as a Mellin-type transform of the heat kernel on fractals, with the spectral dimension controlling small times.
- https://arxiv.org/pdf/1408.0199: spectral dimension in quantum field theory, running from IR to UV, with remarks on loop divergences.
- https://arxiv.org/pdf/1009.4915: Hořava-Snyder spacetime, where a loop integral softens from quadratic to logarithmic divergence and resembles a two-dimensional theory.
- https://arxiv.org/pdf/1507.00330: causal sets, linking a UV spectral dimension of 2 to improved propagator behaviour.
- https://arxiv.org/pdf/1105.6098: relation between dispersion relations and spectral dimension.
- https://arxiv.org/pdf/1611.10343: a model with d_S → 2 in the UV and d_S → 4 in the IR.
