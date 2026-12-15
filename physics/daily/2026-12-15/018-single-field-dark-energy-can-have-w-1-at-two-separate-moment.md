# Single-field dark energy can have w = -1 at two separate moments only if it is frozen in between

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [018-single-field-dark-energy-can-have-w-1-at-two-separate-moment.lean](018-single-field-dark-energy-can-have-w-1-at-two-separate-moment.lean)

## Result
Take a universe driven by one scalar field. Its equation of state is w = (K - V)/(K + V), where K is the kinetic energy and V the potential energy. Consider any stretch of time during which V stays positive along the trajectory. Every era of accelerated expansion qualifies, since acceleration requires V > 2K.

If w = -1 at two different moments of that stretch, then at every moment between them:
- w is exactly -1,
- the field does not move,
- the squared expansion rate H² does not change.

So evolving single-field dark energy can look exactly like a cosmological constant at most once in such an era. A history in which w touches -1, departs, and returns to -1 is excluded. The statement holds for expanding and contracting universes. The model contains only the scalar field and gravity, with no matter.

## How it follows from the hypothesis
1. Since V > 0, w = -1 holds exactly when the field velocity vanishes. The field is therefore at rest at both moments t1 and t2.
2. On [t1, t2], let s be a time at which V along the trajectory is lowest.
3. The field is at rest at s. If s is an endpoint, this is given. If s is an interior time and φ(s) is the largest or smallest field value visited, the velocity vanishes by Fermat's theorem. Otherwise the trajectory covers a full neighbourhood of φ(s) by the intermediate value theorem, so φ(s) is a local minimum of V with positive energy. The hypothesis forbids this.
4. Let e = K + V - V(φ(s)). Then e ≥ K ≥ 0 on [t1, t2], and e(s) = 0 by step 3.
5. The Klein-Gordon equation gives e' = -3H φ'². The Friedmann constraint bounds |3H| by some constant L on the interval. Hence |e'| ≤ 2L e.
6. A Gronwall argument, run forward and backward from s, gives e = 0 on the whole interval. So K = 0 throughout.
7. The field is then constant by the mean value theorem, and H² is constant by the Friedmann constraint.

## Why the hypothesis is needed
With a positive-energy minimum, the field can swing back and forth inside the well and stop at each turning point. The Lean proof uses an exact solution of this kind: V = cosh(2φ)/2, Mpl² = 3/8, and φ(t) = ½ log[(sinh t + sin t)/(sinh t - sin t)].

This field comes to rest between π and 2π and again between 2π and 3π, but it is moving at t = 2π. So w = -1 at two moments and not in between, and Result fails. The solution is started at the first resting time and extended to earlier times by time reflection, with H changing sign, so that it is defined for all times as `World` requires. Between the two resting times the universe is expanding.

```lean
/-- Kinetic energy of the scalar fields at time `t`. -/
def kin {n : ℕ} (φ : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2

/-- Equation of state `w = pressure / energy density = (K - V) / (K + V)`. -/
def eos {n : ℕ} (V : (Fin n → ℝ) → ℝ) (φ : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (kin φ t - V (φ t)) / (kin φ t + V (φ t))

/-- In a one-field universe, during any era of positive potential energy, if the equation of
state equals `-1` at two moments, then in between it is always `-1`, the field is frozen,
and the squared Hubble rate is constant. -/
def Result (w : World) : Prop :=
  w.n = 1 → ∀ t1 t2 : ℝ, t1 < t2 →
    (∀ t ∈ Set.Icc t1 t2, 0 < w.V (w.φ t)) →
    eos w.V w.φ t1 = -1 → eos w.V w.φ t2 = -1 →
    ∀ t ∈ Set.Icc t1 t2,
      eos w.V w.φ t = -1 ∧ w.φ t = w.φ t1 ∧ w.H t ^ 2 = w.H t1 ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The English has the same content as `Result`: one field, V > 0 along the trajectory on [t1, t2], and w = -1 at both ends. The conclusion is w = -1, φ constant and H² constant throughout.
- It says H², not H, and it states that the model has no matter.
- The gloss "every era of accelerated expansion qualifies" is correct. Acceleration needs ρ + 3p = 4K - 2V < 0, so V > 2K ≥ 0.
- The gloss "evolving dark energy can look like a cosmological constant at most once" is slightly looser than the Lean. Read literally, `Result` does not mention a field that is frozen on a subinterval and moves elsewhere in the era. The equations of motion rule that case out: V is C², so a field at rest on an interval sits at a critical point and stays there. The sentence is therefore true, and I do not count it as an overclaim.
- The headline and the "Result" section do not say the claim is conditional on the hypothesis. Only the later sections do. If this is kept, add "if there are no metastable de Sitter vacua" to the headline.

**FROM_WILD**
- The modelling assumptions alone do not give `Result`. A damped field in a positive-energy well stops at successive turning points and moves in between.
- The stated counterexample is plausible on a quick check. For V = cosh(2φ)/2 and 3Mpl² = 9/8, the small-oscillation equation near the minimum is roughly φ'' + 2φ' + 2φ = 0, which is underdamped. The given φ satisfies tanh φ = sin t / sinh t. It is at rest where tan t = tanh t (t ≈ 3.93 and 7.07) and moving at t = 2π.
- The hypothesis is applied at a point the dynamics produces (the lowest V reached on the trajectory), not at a hand-picked instance. It excludes exactly the case that breaks the result.
- The conclusion concerns the history of w, φ and H. It is not a restatement of "no positive local minimum".
- **Main weakness:** the physical idea is short. Turning around twice at positive V requires a well in between, and the hypothesis bans such wells. A referee could fairly call this an easy corollary. The remaining work is handling flat stretches, maxima and endpoints, plus the Gronwall step.
- **Limits on scope:**
  - The result uses only the absence of positive local minima along the path, not the quantitative swampland bound |∇V| ≥ cV.
  - It covers one field only.
  - It has no matter, so it does not apply directly to DESI-era fits.

**NOVELTY**

I ran six web searches, covering:
- w = -1 at most once, and turning points, under the de Sitter swampland conjecture
- oscillating quintessence and the swampland
- monotonic potentials and zeros of the field velocity
- hilltop or uphill turnaround
- freezing, thawing and looping paths in the w-w' plane
- no metastable de Sitter vacuum implying no oscillation at positive V

None returned this statement. The closest results were:
- https://arxiv.org/abs/2601.09803 (Bouhmadi-López and Boiza, oscillating axion-like dark energy). It says w = -1 at each turning point of oscillation about a positive minimum. This is the converse situation. In the text I could read (about the first 100,000 of 118,000 characters), it does not say that a positive minimum is required, and it does not mention the swampland.
- https://arxiv.org/abs/1811.00554 (dark energy and the refined de Sitter conjecture). From the search summary, it covers bounds on 1+w and fine-tuned initial conditions, with no statement about repeated w = -1.
- https://arxiv.org/abs/astro-ph/0610427 (bounds on w for monotonic potentials). This is related, but the PDF did not extract, so I judged it from search summaries only.
- https://arxiv.org/abs/astro-ph/0601052 and https://arxiv.org/abs/astro-ph/0509890 (w-w' plane dynamics). I saw these only as search summaries, which showed no such theorem.
- https://arxiv.org/abs/2407.08793 (trans-Planckian censorship and rolling scalars). From the search summary, it is about how long quasi-de Sitter phases last, not about zeros of the field velocity.

NOT FOUND means these searches did not turn it up. The argument is simple enough that it may exist as an unstated remark or as folklore.
