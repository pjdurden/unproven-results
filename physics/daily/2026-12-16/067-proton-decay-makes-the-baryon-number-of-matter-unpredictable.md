# Proton decay makes the baryon number of matter unpredictable, with a mean-square error growing at least like the number of protons

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I'll read this by hand: first what is proved, then each definition, then what `Result` amounts to. I have not compiled it.

## Bottom line

- **Only two theorems are stated**, and neither mentions `Result`:
  - `sat`: at least one `World` satisfies `Hypothesis`.
  - `notAlways`: at least one `World` does not.
- **`Result` is only a definition.** The file never asserts `Result w` for any `w`, nor `Hypothesis w → Result w`.
- **On paper, `Result w ↔ Hypothesis w` holds for every `w`** (argument below). The file neither states nor proves this.
- **Nothing here says real protons decay.**

## `World`

A `World` consists of the following data and constraints.

- **Species:** a natural number `n`, with species `Fin n`. Since `proton : Fin n` must exist, `n ≥ 1`, so the empty-species case is impossible.
- **Labels:** each species has a real mass ≥ 0, an integer charge and an arbitrary rational baryon number (not restricted to multiples of 1/3).
- **Proton:** one designated species has mass exactly 938.272, charge 1 and baryon number 1. "MeV" appears only in the comment. Other species may have identical labels.
- **Channels:** `channels` is one finite set of product multisets **shared by all parents**, not a set of pairs `a → F`. It may be empty, and may contain zero-rate, empty, one-body or charge-violating multisets.
- **Rates:** `rate a F` is a real number ≥ 0 for every species and every finite multiset, and is 0 when `F ∉ channels`.
- **Physical constraints, only where `rate a F > 0`:**
  - `F` has at least 2 members, counted with multiplicity.
  - The charges in `F` sum to the charge of `a`.
  - The masses in `F` sum to **strictly** less than the mass of `a`.

Consequences:
- Massless species cannot decay.
- No species appears among its own decay products.

Baryon conservation is not assumed. Lepton number, spin and antiparticles are not modelled. The docstring's list of assumptions omits nonnegative masses and the fixed proton values.

## `width` and `survival`

- `width w a` is the finite sum of `rate a F` over `channels`. It is ≥ 0, and is 0 if `channels` is empty or all the rates are 0.
- `survival w a t = exp(−width·t)` for **every real** `t`. Exponential decay is put in by definition, not derived.
  - It is always > 0.
  - It equals 1 at `t = 0`.
  - If the width is 0, it is 1 at all times.
  - If the width is positive and `t < 0`, it exceeds 1, so it is not a probability there.

## `Hypothesis w`

This is the conjunction of two claims:

1. The proton's survival function tends to 0 as `t → +∞`. This is equivalent to width > 0.
2. There is an `F ∈ channels` with strictly positive proton rate whose baryon numbers do not sum to 1.

**The first conjunct is redundant.** One positive rate plus nonnegative others gives positive width. `F ∈ channels` is also redundant, by `rate_supp`. So `Hypothesis w` says exactly: *some positive-rate proton channel has total baryon number ≠ 1.*

- Only one violating channel is needed. Others may conserve baryon number.
- The size and sign of the violation are unrestricted, and the rate may be arbitrarily small.
- "Every proton eventually decays" is formalized only as a limit of a function. There is no statement about individual protons or random decay times.

## The example and the two theorems

`exWorld r`, for `r ≥ 0`, has three species:

| Index | Species | Mass | Charge | Baryon number |
|---|---|---|---|---|
| 0 | proton | 938.272 | 1 | 1 |
| 1 | positron | 0.511 | 1 | 0 |
| 2 | neutral pion | 134.977 | 0 | 0 |

Its one listed channel is `{1, 2}`. The proton decays to it at rate `r`, and all other rates are 0, so the pion is stable here.

- **`sat`** uses `r = 1`: width 1, survival `exp(−t)`, and product baryon number 0 ≠ 1.
- **`notAlways`** uses `r = 0`: the channel is still listed but has rate 0. Both conjuncts fail, and the proof uses the failure of the second.

## `baryonOf`, `branching`, `decayProb`, `avg`

- **`baryonOf F`** is the rational baryon sum cast to ℝ. It is 0 for the empty multiset.
- **`branching F`** is `rate / width`. **Division by zero:** if the width is 0, Lean gives 0/0 = 0, so the branching ratios sum to 0, not 1.
- **`decayProb t F`** is `(1 − survival) · branching F`. If the width is positive and `t < 0`, it is ≤ 0, and strictly negative for positive-rate channels.
- **`avg t f`** is `s·f(1) + Σ_F decayProb(t,F)·f(baryonOf F)`, where `s` is the proton's survival at `t`.
  - For `t ≥ 0` it is a genuine expectation.
  - If the width is 0, then `s = 1` and the sum vanishes, so `avg t f = f(1)`. The 0/0 value is therefore harmless.
  - For `t < 0` with positive width, the weights still sum to 1 but are not all nonnegative.

**Decay products never decay further in this model**, even if the `World` gives them positive widths. "Baryon number at time `t`" therefore means first-generation products only.

## `lumpAvg`

- For `N = 0` it is `f(0)`.
- For `N + 1` it averages over one proton's contribution `x`, then over the remaining `N` protons with `f` shifted by `x`.

For `t ≥ 0` this is the expectation of `f(X₁ + … + X_N)`, with the `Xᵢ` independent and distributed as in `avg`. Independence is built into the recursion. There is no probability space.

## `Result w`

There exists a real `κ > 0` such that for every real `t > 0`, writing `s = survival w proton t`:

1. `s < 1`, and
2. for every natural `N` and every real `c`, `κ·N·s·(1−s) ≤ lumpAvg w t N (b ↦ (b − c)²)`.

**Quantifiers**
- `κ` is chosen before `t`, `N` and `c`, so it is uniform in them. It **may depend on `w`**, and no value or lower bound is given.
- `c` comes last, so it may be tuned to `t`, `N` and `w`. It is a constant guess, not an estimator that uses observations.

**Edge cases**
- **`s < 1` is a claim, not an assumption.** It is equivalent to width > 0, so `Result w` is false when the proton is stable.
- **`t ≤ 0`:** nothing is claimed.
- **`N = 0`:** the inequality is `0 ≤ c²`, which is trivial.
- **`N ≥ 1`:** the left side is strictly positive, since `0 < s < 1`.
- **`t → 0⁺` or `t → ∞`, with `N` fixed:** the left side tends to 0, so the bound becomes weak.

There is no natural-number subtraction anywhere. All the subtractions are in ℝ.

## Why `Result` is equivalent to `Hypothesis`

Assume width > 0, which both sides imply. Let `m` and `v` be the mean and variance of the product baryon number under the branching ratios. For `t > 0`:

- `lumpAvg (b−c)² = N·Var(X) + (N·E[X] − c)²`, which is minimized at `c = N·E[X]`.
- `Var(X) = s(1−s)(1−m)² + (1−s)v`.

So the inequality holds for all `N` and `c` exactly when `κ ≤ (1−m)² + v/s`. As `t` ranges over all positive times, `s` ranges over (0,1), so the largest allowed constant is

**`κ_max = (1−m)² + v = Σ_F branching(F)·(baryonOf F − 1)²`.**

This is positive exactly when some positive-rate channel has baryon number ≠ 1, which is `Hypothesis w`.

So `Result` is a **variance lower bound for a sum of independent variables**, and it carries no more information than the hypothesis. The bound can also be loose: if `v > 0`, the minimum error tends to `N·v > 0` as `t → ∞`, while the stated lower bound tends to 0.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict:** not worth keeping. It is correct and honestly described, but it is the textbook variance of a sum of independent decays with baryon number as the label.

**MATCH**
- The quantifiers agree with the Lean. κ is chosen before t, N and c, and may depend on the world. s < 1 is a conclusion, and c is a constant guess.
- The English discloses the main limits: protons decay independently, and only primary decay products are counted.
- "No sharp prediction" is correctly limited to a nonempty lump, since N ≥ 1 and 0 < s < 1 make the bound strictly positive.
- The star example checks out: √(10^57 × 1/4) ≈ 1.6 × 10^28.
- κ = 1 for positron plus pion comes from the proof, not from `Result`, which only says some κ > 0 exists. The English says so.
- Two minor overreaches:
  - The headline says "matter", but the model covers only a lump of independent free protons.
  - The √N growth holds at fixed t. The bound itself goes to 0 as t → 0 or t → ∞.

**FROM_WILD**
- **In its favour:** baryon violation is logically necessary. If every open channel had baryon number 1, the guess c = N would have zero error. The hypothesis is therefore not idle, and this is the closest of the calls.
- **It is used only to make one constant nonzero.** The best constant is κ = Σ_F branching(F)·(ΔB_F)². It is positive exactly when some open channel has ΔB ≠ 0, which is the hypothesis itself. The rest is E[(B − c)²] = N·Var + (N·m − c)² plus Jensen's inequality (μ² ≤ κ).
- **It is close to a restatement.** `Result` is equivalent to `Hypothesis` in every world. In this model it says "the total of a label is random if and only if random decays can change that label".
- **The randomness is put in by the model.** Exponential survival, branching ratios and independence are all definitions. Unpredictability follows from them for any label a decay can change.
- **Nothing specific to proton decay is used.** Masses, charge conservation, kinematics, the two-body condition and the proton's identity play no role in the argument. The same proof covers any unstable species and any additive label its decays change.
- The "cannot hide in the average" remark is the best part, but it only says that a nonzero random variable with zero mean has positive variance.

**NOVELTY**
- I ran four web searches and judged from result listings and summaries. I did not open the sources in full.
- **Searches:**
  1. Proton decay with baryon number variance and √N.
  2. Binomial variance of surviving nuclei.
  3. Baryon violation with conserved mean but growing variance.
  4. Compound-sum variance with branching ratios.
- **Known core:** with one channel to baryon number 0, B is the number of surviving protons. Its variance is the binomial N·s·(1 − s), which is the claimed bound with κ = 1. Several channels give a standard compound sum, handled by the law of total variance.
  - Binomial treatment of decay, MSU notes: https://www2.chemistry.msu.edu/courses/cem988nuclear/lectures/Chem988_S09-Ch3.pdf
  - Each nucleus as a Bernoulli trial, Illinois NPRE 441: https://courses.grainger.illinois.edu/npre441/sp2020/lctr%20notes/lecture_chapter6_2020_part1.pdf
  - Law of total variance: https://en.wikipedia.org/wiki/Law_of_total_variance
- **Related idea:** net baryon number arising from a random walk with no average bias appears in "Random-walk baryogenesis via primordial black holes": https://arxiv.org/pdf/1604.00468. The mechanism is different (black-hole absorption, not proton decay).
- **Not found:** no source states this exact bound for proton decay with general channels. I still mark it KNOWN because the content is a direct instance of textbook decay statistics, and the missing wording is only a relabelling.
