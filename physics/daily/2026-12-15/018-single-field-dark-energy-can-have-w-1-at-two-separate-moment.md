# Single-field dark energy can have w = -1 at two separate moments only if it is frozen in between

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I read this by hand and haven't compiled it. I'll go through the definitions, then the two theorems, then what is missing.

## Bottom line

The file proves only two things: some `World` satisfies `Hypothesis`, and some `World` does not. Both witnesses have zero scalar fields. `Result` is only a definition. **Nothing here asserts or proves `Result w`, or `Hypothesis w → Result w`.**

## `World`

A `World` consists of:

- **Number of fields:** a natural number `n`, with 0 allowed.
- **Potential:** a function `V : ℝⁿ → ℝ` that is C² everywhere. It need not be bounded below, positive or nonconstant.
- **Planck mass:** a real `Mpl > 0`. It is a free parameter, not set to 1.
- **Trajectory:** one C² function `φ : ℝ → ℝⁿ`, defined for **all** real times.
- **Hubble rate:** an arbitrary function `H : ℝ → ℝ`. It is not assumed continuous, differentiable, positive or nonzero.
- **Klein–Gordon:** for every real `t` and every `i`, `φᵢ'' + 3Hφᵢ' + ∂ᵢV(φ) = 0`.
- **Friedmann:** for every real `t`, `3 Mpl² H² = ½ Σᵢ(φᵢ')² + V(φ)`.

Consequences and gaps:

- **No junk derivatives.** `φ` and `V` are C², so every `deriv` and `fderiv` in the structure is a genuine derivative.
- **The sign of `H` is loosely constrained.** Friedmann fixes only `H²`. Where `φ' ≠ 0`, Klein–Gordon determines `H` and makes it locally continuous. Where `φ' = 0`, the sign of `H` is free, so `H` may jump between `+h` and `−h`. Contracting universes are allowed.
- **The second Einstein equation is absent.** `Ḣ = −|φ'|²/(2Mpl²)` is not a field. It follows where `H` is differentiable and nonzero, but not across sign jumps.
- **There is no scale factor.** "Flat FRW" appears only through the form of the equations.
- **Solutions must exist for all time.** Solutions with a singularity at finite time, such as an ordinary Big Bang, are excluded.
- **The background restricts `V`.** Friedmann forces `½|φ'|² + V(φ) ≥ 0` along the trajectory. For `n = 0` it forces `V ≥ 0` at the only point.
- **"Quantum gravity" appears only in comments.** No field encodes it.

## `Hypothesis w`

There is no point `p ∈ ℝⁿ` such that `V(p) > 0` and `V(q) ≥ V(p)` for all `q` in some neighbourhood of `p`.

- **It concerns only `n` and `V`.** It ignores `φ`, `H` and `Mpl`, and covers all of field space, including points the trajectory never visits.
- **Local minima are non-strict.** It therefore also forbids `V` from being constant and positive on any nonempty open set. Global minima count too, so "metastable" is not expressed.
- **It allows** minima with `V ≤ 0`, positive local maxima, saddles and inflection points that are not local minima, and positive potentials that decrease towards an unattained infimum.
- **It holds trivially** if `V ≤ 0` everywhere.
- **For `n = 0`,** field space is a single point, which is automatically a local minimum. `Hypothesis` then says `V ≤ 0` there. With Friedmann, this means `V = 0` and `H = 0` at all times.

Two comments are inaccurate:

- **"Any positive potential energy must therefore roll" is false.** A field can sit forever at a critical point that is not a local minimum. For example, take `n = 1`, `V(x) = 1 − x²`, `φ = 0` and `H² = 1/(3Mpl²)`.
- **"Qualitative form" of the 2018 conjecture is generous.** The original bound `|∇V| ≥ cV/Mpl`, with `c > 0`, forbids every critical point with `V > 0`. This hypothesis forbids only local minima and contains no gradient bound or constant `c`, so it is strictly weaker.

## The two theorems

- **`sat`:** there exists a `World` satisfying `Hypothesis`. The witness has `n = 0`, `V = 0`, `Mpl = 1`, `H = 0`: no fields, and empty static space.
- **`notAlways`:** there exists a `World` violating `Hypothesis`. The witness has `n = 0`, `V = 3`, `Mpl = 1`, `H = 1`: no fields, and a pure positive cosmological constant.

In both, Klein–Gordon is vacuous because there is no index `i`. Neither shows anything about a world with an actual scalar field. `Result` is vacuously true in both, so they do not test it either.

## `kin` and `eos`

- **`kin φ t`** is `½ Σᵢ(φᵢ'(t))²`. It is 0 when `n = 0`. The definition accepts any `φ`, and a component not differentiable at `t` contributes 0. That cannot happen for a `World`'s `φ`.
- **`eos V φ t`** is `(K − V)/(K + V)`, with Lean's convention `x/0 = 0`. In a `World`, `K + V = 3Mpl²H²`, so the denominator vanishes exactly when `H(t) = 0`. There `eos` is 0, which falsely reads as pressureless matter.
- **When `V > 0`,** the denominator is positive, and `eos = −1` holds exactly when `K = 0`, that is, when every `φᵢ' = 0`.

## `Result w`

**If `n = 1`**, then for all real `t1 < t2`, if

1. `V(φ(t)) > 0` for every `t` in the closed interval `[t1, t2]`, and
2. `eos = −1` at `t1` and at `t2`,

then for every `t` in `[t1, t2]`: `eos(t) = −1`, `φ(t) = φ(t1)`, and `H(t)² = H(t1)²`.

- **For `n ≠ 1`** it is vacuously true, including for `n = 0` and all multi-field worlds.
- **Division by zero never matters,** because premise 1 makes the denominator positive throughout the interval.
- **In plain terms:** if the single field is momentarily at rest at two times, with positive potential throughout, then it never moved between them.
- **The three conclusions are not independent.** Given the premises, each one holding throughout the interval implies the other two.
- **Only `H²` is constant, not `H`.** While the field is frozen, `H` may switch sign arbitrarily.
- **It says nothing about times outside `[t1, t2]`,** and it does not say that such a pair of times exists.

## How `Result` relates to `Hypothesis`

`Result` does not mention `Hypothesis`, and its docstring doesn't say it is needed. **As a claim about every `World`, `Result` is false.** Take `V(x) = 1 + 50x²` and `Mpl = 1`. The field oscillates with damping about the positive minimum, so it is at rest at successive turning points but moves between them. To get a solution for all time, start at a turning point and reflect it in time, flipping the sign of `H` there. The structure permits that jump.

With `Hypothesis` added, the implication appears to be true, by this paper argument:

1. If the field moved, choose a maximal interval on which `φ' ≠ 0`. The field is at rest at both ends.
2. Klein–Gordon at the ends shows that `V` does not increase going inward from either endpoint, to first order.
3. If the minimum of `V` over the traversed range were at an endpoint, that endpoint would be an equilibrium. ODE uniqueness would then prevent the field from leaving or reaching it in finite time.
4. So the minimum is in the interior, giving a local minimum with `V > 0`, which contradicts `Hypothesis`.

That theorem, `∀ w, Hypothesis w → Result w`, is the substantive claim, and it is neither stated nor proved in this file.

Referee:
MATCH: NO
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The three bullets and the sentence "touches -1, departs, and returns to -1 is excluded" translate `Result` correctly. The prose around them claims more than `Result` does, in two places:

1. **Spatial flatness is never stated.**
   - The English says "a universe driven by one scalar field" and lists its limits as "only the scalar field and gravity, with no matter". `World` hard-codes the flat Friedmann constraint, 3Mpl²H² = K + V.
   - This matters. With curvature, a frozen field gives H² = V/(3Mpl²) - k/a², which is not constant in general. The third bullet (H² does not change) is therefore false for the broader class the English describes.
2. **"At most once in such an era" is stronger than `Result`.**
   - `Result` constrains only the times between t1 and t2. Taken alone, it allows a field that is frozen on [t1, t2] and evolves before or after, so w = -1 throughout an interval within an evolving era.
   - Excluding that needs a further ODE-uniqueness argument: a field at rest at a critical point stays there. That appears true in `World`, but it is neither in `Result` nor mentioned in the English.

Smaller points:
- `World` requires the solution to exist for all real t, which excludes ordinary Big Bang solutions. The English mentions this only in passing, in the counterexample section.
- The remark that acceleration requires V > 2K is correct, but it is not in the Lean.

Both main problems can be fixed by rewording. Add "spatially flat", and replace "at most once" with "cannot be -1 at two moments and differ from -1 in between".

**FROM_WILD.**
- `Result` is false for a general `World`. A field oscillating in a positive-energy well is at rest at successive turning points and moves between them. The stated cosh(2φ)/2 example is of this kind, and I did not recheck its algebra.
- The modelling assumptions alone therefore do not give `Result`. The ban on positive local minima is what removes these cases.
- The hypothesis is applied at a point the dynamics produces, the lowest V along the trajectory. It is not used vacuously or as a restatement. Positivity also matters, since the hypothesis allows minima with V ≤ 0.
- Main reservation: the core is elementary. It is close to the contrapositive of "a field that stops twice has crossed a well". The remaining work is the endpoint case, handled by the Gronwall step.
- The hypothesis is also only the weak "no positive local minimum" form. It is not the 2018 gradient bound |∇V| ≥ cV/Mpl, so the result should not be presented as a consequence specific to that bound.

**NOVELTY.** I found no statement of this result. This was a limited search: six queries and two page fetches, mostly read through search summaries and not full papers. The ingredients are standard, so it could exist as an unindexed remark or as folklore.

Searches covered:
- w = -1 at two moments, turning points and a positive minimum
- the swampland conjecture with field velocity vanishing at most once
- hilltop or turning-point quintessence histories
- rigorous scalar-field FRW theorems (Miritzis, Rendall)
- oscillating w(z) without a de Sitter minimum
- climbing scalars with a single reversal

Closest related work:
- https://arxiv.org/abs/1806.08362 : the source conjecture.
- https://arxiv.org/abs/2506.19053 : phantom-crossing evidence. Its abstract says nothing about repeated w = -1 or turning points.
- https://arxiv.org/abs/gr-qc/0303014 : Miritzis, flat and negatively curved FRW with an arbitrary non-negative potential. This is the likeliest place for a related lemma. The PDF text could not be read, so I have not ruled it out.
- https://arxiv.org/pdf/0908.3452 : asymptotic stability of equilibria at non-negative local minima of V.
- https://arxiv.org/pdf/1009.0874 : climbing scalars, where the field climbs an exponential potential, reverses and descends. This is a special case consistent with the claim, with no general theorem found.
- https://arxiv.org/pdf/1811.00554 and https://arxiv.org/pdf/2503.19428 : swampland quintessence. The search summaries showed no such statement.
