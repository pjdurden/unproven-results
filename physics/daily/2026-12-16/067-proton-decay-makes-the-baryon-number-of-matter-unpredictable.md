# Proton decay makes the baryon number of matter unpredictable, with a mean-square error growing at least like the number of protons

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human
- Lean: [067-proton-decay-makes-the-baryon-number-of-matter-unpredictable.lean](067-proton-decay-makes-the-baryon-number-of-matter-unpredictable.lean)

## Result

Take a lump of N protons and wait a time t > 0. Each proton has either survived (baryon number 1) or been replaced by the products of one of its channels, chosen with its branching ratio. Protons decay independently, and the lump's baryon number is that of the surviving protons plus the primary decay products.

Let s(t) be the survival probability of one proton. There is a constant κ > 0, depending only on the world and not on t, N or the guess, such that for every t > 0:

- s(t) < 1, and
- for every N and every real number c offered as a prediction of the lump's baryon number B, the mean-square error satisfies E[(B - c)²] ≥ κ · N · s(t) · (1 - s(t)).

So no prediction of the baryon number of a nonempty lump can be sharp at any positive time, and at fixed t the root-mean-square error grows at least like √N. This holds even if the violating channels cancel so that the average baryon number never changes: the violation cannot hide in the average.

For example, if every decay is proton to positron plus pion, the proof gives κ = 1. For 10^57 protons, roughly a star, the root-mean-square error at one half-life is then at least about 1.6 × 10^28 units for any prediction.

## How it follows from the hypothesis

1. **Positive width.** The hypothesis supplies an open proton channel F whose baryon number differs from 1. Its rate is one term in a sum of nonnegative rates, so the total width Γ is positive (`width_pos`). Hence s(t) < 1 for t > 0 (`surv_lt`), and the outcome probabilities add to 1 (`total_prob`).
2. **Positive kick.** Let κ be the branching-weighted mean of (ΔB)², where ΔB is the baryon change in a decay. The violating channel contributes a strictly positive term and no term is negative, so κ > 0 (`kick_pos`). Squares cannot cancel, although the mean of ΔB can.
3. **One proton.** Let μ be the branching-weighted mean of ΔB. The one-proton variance is V = (1 - s)κ - (1 - s)²μ². Expanding the nonnegative sum of branching × (ΔB - μ)² gives μ² ≤ κ. Therefore V - s(1 - s)κ = (1 - s)²(κ - μ²) ≥ 0 (`drift_sq_le`, `vari_lower`).
4. **N protons.** Let m be the one-proton mean baryon number. Induction on N, for all guesses c at once, gives the exact identity E[(B - c)²] = N·V + (N·m - c)² (`lump_quad`).
5. **Conclusion.** Dropping the last square and inserting step 3 gives the bound for every c (`main`).

## Why the hypothesis is needed

Baryon violation itself does the work, not instability alone. If the proton were unstable but every open channel had baryon number 1, then B = N with certainty. The guess c = N would have zero error, and the bound would fail for every κ > 0.

The theorem `reverse` proves this in general: Result implies the full hypothesis, both the eventual decay and the baryon-violating channel. Result therefore fails in every world where the hypothesis fails. The theorem `needs` applies this to the world provided by `notAlways`.

```lean
/-- Baryon number carried by a collection of particles, as a real number. -/
def baryonOf (w : World) (F : Multiset (Fin w.n)) : ℝ :=
  (((F.map w.baryon).sum : ℚ) : ℝ)

/-- Branching ratio of the proton into the products `F`. -/
def branching (w : World) (F : Multiset (Fin w.n)) : ℝ :=
  w.rate w.proton F / width w w.proton

/-- Probability that a proton has decayed into `F` by time `t`. -/
def decayProb (w : World) (t : ℝ) (F : Multiset (Fin w.n)) : ℝ :=
  (1 - survival w w.proton t) * branching w F

/-- Average of `f (baryon number)` for one initial proton at time `t`: either it survives,
with baryon number 1, or it has been replaced by the products of one of its channels. -/
def avg (w : World) (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  survival w w.proton t * f 1 +
    ∑ F ∈ w.channels, decayProb w t F * f (baryonOf w F)

/-- Average of `f (total baryon number)` for a lump of `N` initial protons that decay
independently, obtained by averaging over the protons one at a time. -/
def lumpAvg (w : World) (t : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | N + 1, f => avg w t (fun x => lumpAvg w t N (fun b => f (b + x)))

/-- At every positive time, every prediction `c` of the baryon number of a lump of `N`
protons has a mean-square error of at least `κ N s (1 - s)`, where `s < 1` is the
one-proton survival probability and `κ > 0` does not depend on the time, `N` or `c`. -/
def Result (w : World) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 < t →
    survival w w.proton t < 1 ∧
    ∀ (N : ℕ) (c : ℝ),
      κ * (N : ℝ) * (survival w w.proton t * (1 - survival w w.proton t))
        ≤ lumpAvg w t N (fun b => (b - c) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The body agrees with Result on every point: κ > 0 is chosen before t, N and c; s(t) < 1 for t > 0; and the bound is κ·N·s(1−s) for every real c.
- "Cannot be sharp for a nonempty lump" is justified, because s is an exponential. So 0 < s < 1 for t > 0, and the bound is strictly positive when N ≥ 1.
- The √N growth is correctly limited to fixed t.
- The numerical example checks out. With ΔB = −1, κ = 1, and √(10^57 × 1/4) ≈ 1.6 × 10^28.
- The headline is looser than the body in three ways. These are wording faults, not false claims:
  - "Matter" really means a collection of independent protons. Neutrons, bound nuclei and later decays of the products are not modelled, though the body does say "primary decay products".
  - "Unpredictable" means no constant guess c has small mean-square error.
  - The headline leaves out the factor s(1−s), which goes to 0 at late times. In this model the bound therefore becomes empty as t → ∞.

**FROM_WILD**
- Baryon violation does real work. If the proton were unstable but every open channel had baryon number 1, then B = N exactly. The guess c = N would have zero error, and Result would fail.
- If the proton were stable, s < 1 would fail. The modelling assumptions alone therefore do not give Result, and neither does instability alone.
- The violating channel is used for a general world, not a chosen example. It is what makes κ = ⟨(ΔB)²⟩ positive.
- The result also covers the case where the mean of ΔB is zero, which is not an immediate reading of the hypothesis.
- Reservations:
  - The step from hypothesis to Result is elementary: the variance of a sum of independent random jumps, plus Jensen's inequality (μ² ≤ κ).
  - The growth with N comes from the assumed independence, not from proton decay.
  - Result is equivalent to the hypothesis in this model (`reverse`), and the case N = 1, c = 1 already recovers it. I do not call it a restatement, because it bounds a different quantity, the prediction error for N protons. This is still the weakest part of the case for keeping it.
  - The "eventually decays" half adds nothing, since it already follows from one open violating channel.

**NOVELTY**
I ran four web searches and judged them from result summaries; I did not read the papers in full. They covered baryon-number variance from proton decay, variance growth with conserved mean, white-dwarf or stellar proton decay with fluctuations, and binomial decay statistics. None showed this bound for proton decay, or the point that violation cannot hide in the average. "Not found" is therefore limited to that search.

Closest related work:
- **Textbook core:** the number of survivors among N independent decaying systems has variance N·p(1−p). For the positron-plus-pion case, the result is exactly this formula. https://arxiv.org/pdf/2408.06411 and https://www2.chemistry.msu.edu/courses/cem988nuclear/lectures/Chem988_S09-Ch3.pdf
- **Baryon number as a random walk, with spread despite zero mean:** https://arxiv.org/pdf/1604.00468 (primordial black holes), https://arxiv.org/pdf/2008.08549 (stochastic baryogenesis) and https://arxiv.org/pdf/hep-ph/0202115 (Chern-Simons diffusion). The idea of variance without a mean shift is therefore not new in itself, but the mechanisms differ.
- **Proton decay in white dwarfs, including a Monte Carlo treatment:** https://arxiv.org/pdf/0808.1301 and https://arxiv.org/pdf/astro-ph/9701131. The summaries mention no variance bound.

**Overall:** marginal keep. The claim is correct, stated accurately and depends on the hypothesis, but a physicist would regard it as a short exercise. Its only distinctive content is the uniform bound that survives cancellation of the mean. It should be presented as a simple consequence, not a discovery.
