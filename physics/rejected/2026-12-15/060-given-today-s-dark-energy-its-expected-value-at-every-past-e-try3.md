# Given today's dark energy, its expected value at every past epoch equals today's value, while its forecast fades as the square of the matter density

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [060-given-today-s-dark-energy-its-expected-value-at-every-past-e-try3.lean](060-given-today-s-dark-energy-its-expected-value-at-every-past-e-try3.lean)

## Result

Let dark energy be the causal-set fluctuation of the hypothesis. Fix a past epoch `a`, a present epoch `k` and a future epoch `b`, with `a ≤ k ≤ b`.

1. **Looking back, it is constant on average.** Condition on any attainable record of dark energy from the present `k` up to `b` (taking `b = k`, just today's value). The conditional mean of the dark-energy density at the past epoch `a` is exactly today's value `x k`. It does not depend on how far back `a` lies or on what happens after `k`.
2. **Looking forward, it fades.** Condition on any attainable record from `a` up to the present `k`. The conditional mean of the dark-energy density at the future epoch `b` is `(V k / V b) * x k`.
3. **The fading rate is set by matter.** The factor `V k / V b` equals `(rhoM b / rhoM k)^2` up to a factor of at most `10^4` either way, so the forecast falls like the square of the ambient density.

This is surprising because the typical size of this dark energy follows the ambient density, which was far larger in the past. One would therefore expect a measured value today to imply a larger value earlier. It does not: all the past growth is in the scatter, and none is in the conditional mean. Averaged over histories that share today's value, an ever-changing random dark energy has the past of a true cosmological constant. The same average does not continue into the future, so the conditional means distinguish past from future.

Every attainable finite record has positive probability, because atom counts are integers. Conditioning is therefore ordinary division by a probability.

## How it follows from the hypothesis

1. **Records are atom counts.** By clause (1), with `α ≠ 0`, almost surely `rhoL i = α (N_i - V_i)/V_i`. Fixing dark energy on a range of epochs is then the same event, up to probability zero, as fixing the counts `N_i` there (`record_ae`).
2. **Adding one atom.** The Poisson weights satisfy `(n+1) p_r(n+1) = r p_r(n)`. Summing over all finite configurations gives, for any event `E` on finitely many shells, `E[ω_i ; E] = dV_i · P(E after adding one atom to shell i)` (`mecke`, `mecke_real`).
3. **Looking back.** Take `E` to fix `N_k, ..., N_b`. Adding an atom to any shell `i ≤ k` raises all these counts by one, so the shifted event `E'` is the same for every such `i`. Summing over shells gives `E[N_j ; E] = V_j P(E')` for every `j ≤ k`.
4. **Eliminating the shifted event.** On `E` the count `N_k` is a constant `c`, so step 3 with `j = k` gives `c P(E) = V_k P(E')`. Hence `E[N_a ; E] = V_a (c/V_k) P(E)`. Substituting in `α (N_a - V_a)/V_a`, the volume `V_a` cancels and leaves `α (c - V_k)/V_k = x k` (`back_core`).
5. **Looking forward.** Take `E` to fix `N_a, ..., N_k`. Adding an atom to a shell `i > k` leaves `E` unchanged, so each later shell contributes its mean `dV_i`. Induction on epochs gives `E[N_b ; E] = (c + V_b - V_k) P(E)`, and the conditional mean of `rhoL b` is `(V_k/V_b) x k` (`fwd_core`).
6. **Matter sets the rate.** Clause (2) bounds `α²/V` by `rhoM²` within a factor 100 at both epochs. Dividing the two bounds removes `α` and gives the stated range for `V_k/V_b` (`alg3`).

## Why the hypothesis is needed

`needs` uses a world with the same matter, volumes and sprinkling, but with dark energy `(-1)^k * rhoM k`. This dark energy is always comparable to the ambient density and changes sign at every step, yet it is not the atom-count fluctuation. Its value at epoch 0 is positive and its value at epoch 1 is negative, so the mean at epoch 0 given the value at epoch 1 is not the value at epoch 1. Comparable size and changing sign are therefore not enough. The result needs dark energy to be the Poisson noise of spacetime atoms.

```lean
open MeasureTheory

/-- The event that the dark-energy density takes the values `x i` at all epochs
`i` from `a` to `b`. -/
def Record (w : World) (a b : ℕ) (x : ℕ → ℝ) : Set (ℕ → ℕ) :=
  {ω | ∀ i, a ≤ i → i ≤ b → w.rhoL i ω = x i}

/-- Conditional mean of the dark-energy density at epoch `j`, given the event `E`. -/
def meanGiven (w : World) (j : ℕ) (E : Set (ℕ → ℕ)) : ℝ :=
  (∫ ω in E, w.rhoL j ω ∂w.P) / (w.P E).toReal

/-- For a past epoch `a`, a present epoch `k` and a future epoch `b`:
* given any attainable record from the present on, the mean past dark energy is exactly the
  present value;
* given any attainable record up to the present, the mean future dark energy is the present
  value times `V k / V b`;
* that factor is the squared ratio of ambient densities, up to at most `10^4` either way. -/
def Result (w : World) : Prop :=
  ∀ (a k b : ℕ) (x : ℕ → ℝ), a ≤ k → k ≤ b →
    (w.P (Record w k b x) ≠ 0 →
      Integrable (w.rhoL a) (w.P.restrict (Record w k b x)) ∧
        meanGiven w a (Record w k b x) = x k) ∧
    (w.P (Record w a k x) ≠ 0 →
      Integrable (w.rhoL b) (w.P.restrict (Record w a k x)) ∧
        meanGiven w b (Record w a k x) = w.V k / w.V b * x k) ∧
    ((w.rhoM b / w.rhoM k) ^ 2 / 10000 ≤ w.V k / w.V b ∧
      w.V k / w.V b ≤ 10000 * (w.rhoM b / w.rhoM k) ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict:** not worth keeping as a physics result. It is a textbook reverse-martingale identity with the variables renamed as dark energy.

**MATCH**
- Parts 1 and 2 of the numbered English statement are faithful to Result. The surrounding claims go further than Result does.
- The headline says the forecast "fades as the square of the matter density". Result proves only that `V k / V b` lies within a factor of 10^4 either way of `(rhoM b / rhoM k)^2`. When the ambient density changes by less than about a factor of 100 between epochs, the matter bound does not even show that the forecast fades. The English discloses the 10^4 in item 3, but the headline drops it, and "so the forecast falls like the square" overstates it.
- `rhoM` is defined as matter plus radiation, not matter alone.
- "All the past growth is in the scatter" is a claim about conditional variance. Result contains no variance statement.
- "The result needs dark energy to be the Poisson noise of spacetime atoms" is not proved. The `needs` world shows only that one particular alternative fails. The claim is also false as a necessity claim, as explained under FROM_WILD.

**FROM_WILD**
- The Poisson law, independent shells, nested volumes and FRW scaling are all fields of `World`, so they are modelling assumptions. The hypothesis contributes mainly clause (1), the definition `rhoL = α(N − V)/V`.
- After that substitution, the rest is standard probability:
  - Backward: given N_k = c, each earlier count is Binomial(c, V_a/V_k), so E[N_a/V_a | N_k, N_{k+1}, ...] = N_k/V_k. This is the reverse-martingale property of a sample mean.
  - Forward: N − V is a martingale with independent increments, so E[(N_b − V_b)/V_b | past] = (V_k/V_b)(N_k − V_k)/V_k.
- Spacetime atoms are not essential. Replace N − V by a Brownian motion run in volume time, or by any integrable centred Lévy process in V, and both conditional means are unchanged. The result does not detect discreteness or Poisson statistics.
- Clause (3), the sign change, is not used in the described derivation.
- Clause (2), "always comparable to the ambient density", is used only for the 10^4 bracket. The `scaling` field alone already gives V ~ rhoM^(-2) up to constants, so the hypothesis supplies only the numerical constant.
- The past/future asymmetry comes from dividing a running sum by its length. Any running average shows it, so it is not a feature of dark energy.

**NOVELTY**
- I found no source that states this conditional-mean result for everpresent Λ. NOT FOUND applies only to the dark-energy wording, because the underlying mathematics is known.
- Searches covered:
  - everpresent Λ with conditional expectation, martingale or random walk
  - correlation between epochs and forecast decay
  - Λ conditioned on today's value, time asymmetry and DESI
  - the Poisson N(t)/t reverse martingale
  - S_n/n and Lévy X_t/t backward martingales
- Known mathematics (S_n/n is a backward martingale):
  - https://androma.org/theorems/520
  - https://josephweaver.github.io/probability/STT882/lec23.html
- Related model papers that surfaced, with no such statement in the abstracts or search extracts I saw:
  - https://arxiv.org/abs/astro-ph/0209274 (running-sum, random-walk model)
  - https://arxiv.org/abs/gr-qc/0612128
  - https://arxiv.org/abs/1210.2589
  - https://arxiv.org/abs/1703.06265
  - https://arxiv.org/abs/2304.03819
  - https://arxiv.org/abs/2307.13743
  - https://arxiv.org/abs/2311.14881
  - https://arxiv.org/abs/2407.03395
- Limit of the search: I did not read these papers in full. The PDF fetches of 2304.03819 and 1703.06265 failed or returned unreadable text, so a passing remark in the body of a paper could have been missed.
