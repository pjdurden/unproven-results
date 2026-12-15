# A one-signed push shorter than half the partner's period cannot hide Lee-Wick acausality, and two kicks at exactly that spacing can

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [072-a-one-signed-push-shorter-than-half-the-partner-s-period-can-try2.lean](072-a-one-signed-push-shorter-than-half-the-partner-s-period-can-try2.lean)

## Result
Units have ħ = c = 1. Push a particle species with a finite train of kicks, all of the same sign. Kick `t` has strength `a t > 0`. In the energy plane the driven response is the drive amplitude `Σ a_t e^{iEt}` times the propagator. A singularity with `Im E > 0` means that something comes out before the push.

For every species there is a complex energy `z₀ = M + iγ`, with `M` above the species' light mass and `γ > 0`, such that:

1. **Short pushes always reveal it.** If all kicks lie within a time shorter than `π/M`, the driven response is still singular at `z₀`. This holds for any number of kicks, any timing and any positive strengths.
2. **The bound is sharp.** Some train of positive kicks with total duration at most `π/M` removes the singularity at `z₀` completely. The proof uses two kicks, at times `0` and `π/M`, with strengths `e^{-γπ/M}` and `1`.

In the proof `z₀` is the position of the wrong-sign partner pole, so `M` is the partner mass. Then `π/M`, half an oscillation period of the partner, is the exact minimum duration of a one-signed push that can conceal the partner's acausal signal. The minimum depends on the partner's mass. It does not depend on its width or on the size of its residue.

The second part concerns the singularity at `z₀` only. If a species has other poles in the upper half plane, the two kicks need not remove those. Pushes that change sign are not covered.

## How it follows from the hypothesis
1. The hypothesis gives each species a partner pole `q` with `Im q.pos > 0`, at which the full propagator is unbounded. Take `z₀ = q.pos`. Then `Re z₀` is the partner mass, which is positive and exceeds the light mass.
2. At `z₀` a kick at time `t` contributes `a_t e^{-γt} e^{iMt}`, an arrow in the complex plane at angle `Mt` (`term_re`).
3. If the train lasts less than `π/M`, let `c` be the midpoint between the first and last kick. Every angle `M(t - c)` lies strictly between `-π/2` and `π/2`. After rotation by `e^{-iMc}`, every arrow has positive real part, so the sum cannot vanish (`drive_ne`).
4. The drive amplitude is differentiable, hence continuous. A continuous factor that is nonzero at `z₀` cannot remove unboundedness there (`poleAt_mul`). This proves part 1.
5. For two kicks separated by `π/M`, the second arrow is turned by exactly `π` and shrunk by `e^{-γπ/M}`. The chosen strengths make the two arrows cancel, so the drive vanishes at `z₀` (`two_kick`).
6. A differentiable drive that vanishes at `z₀` is bounded by a constant times `|E - z₀|` near `z₀`. That compensates every term `r/(E - z₀)` (`locBdd_near`). A term with its pole at `p ≠ z₀` is bounded near `z₀`, because there `|E - p|` stays above `|z₀ - p|/2` (`locBdd_away`).
7. Induction over the list of poles shows the whole driven response is bounded near `z₀` (`locBdd_sum`, `locBdd_driven`). This proves part 2.

## Why the hypothesis is needed
The result needs a real singularity in the upper half energy plane, which is the acausal claim itself. In the ordinary world with one stable particle and no partner, the propagator is `1/(E - 1)`, whose only singularity is on the real axis. A single kick then gives a response that is bounded near every point with `Im E > 0`, so part 1 fails for every candidate `z₀`. The theorem `needs` proves this.

The time scale also comes from the partner: `π/M` is set by the real part of the acausal pole, and the strength ratio of the two hiding kicks is set by its position in the plane, through `e^{-γπ/M}`.

```lean
/-- Energy-space amplitude of a finite train of kicks: a kick of strength `a t` at each
time `t` in the finite set `T`. -/
def drive (T : Finset ℝ) (a : ℝ → ℝ) (E : ℂ) : ℂ :=
  ∑ t ∈ T, (a t : ℂ) * Complex.exp (Complex.I * E * (t : ℂ))

/-- Energy-space response of species `i` to the kick train `(T, a)`. -/
def driven (w : World) (i : Fin w.n) (T : Finset ℝ) (a : ℝ → ℝ) (E : ℂ) : ℂ :=
  drive T a E * energyPropagator w i E

/-- Every species has an upper-half-plane energy `z₀`, heavier than its light mass, such that
every train of positive kicks lasting less than `π / Re z₀` leaves the response singular
at `z₀`, while some train of positive kicks lasting at most `π / Re z₀` removes
that singularity. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ z₀ : ℂ, w.lightMass i < z₀.re ∧ 0 < z₀.im ∧
    (∀ (T : Finset ℝ) (a : ℝ → ℝ), T.Nonempty → (∀ t ∈ T, 0 < a t) →
      (∀ s ∈ T, ∀ t ∈ T, t - s < Real.pi / z₀.re) →
      PoleAt (driven w i T a) z₀) ∧
    (∃ (T : Finset ℝ) (a : ℝ → ℝ), T.Nonempty ∧ (∀ t ∈ T, 0 < a t) ∧
      (∀ s ∈ T, ∀ t ∈ T, t - s ≤ Real.pi / z₀.re) ∧
      ¬ PoleAt (driven w i T a) z₀)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The two numbered parts follow Result faithfully, and the English admits that the second part concerns `z₀` only. The title and the closing sentences claim more than that.
- Result only says that some `z₀` exists with `Re z₀ > lightMass` and `Im z₀ > 0`. It never says `z₀` is a pole in `extraPoles`, that it has negative residue, or that `Re z₀` is the partner mass.
- So "half the partner's period", "exact minimum duration … that can conceal the partner's acausal signal", and "does not depend on its width or on the size of its residue" come from the proof's choice of witness, not from the theorem. The text flags this ("In the proof…"), but the headline states it as the result.
- The title says two kicks "can" hide Lee-Wick acausality. Result removes the singularity at one point only. With other upper-half-plane poles, the acausality stays visible.
- "Something comes out before the push" is interpretation. Result contains no time-domain statement.

**2. From the wild part.** The hypothesis supplies one thing: a point `z₀` with `Im z₀ > 0` where the propagator is unbounded. Everything else is ordinary mathematics.
- Part 1 is the fact that a sum of positive multiples of `e^{iz₀t}` cannot vanish if the phases span less than π. Multiplying by a continuous nonzero factor then preserves unboundedness.
- Part 2 is a two-term cancellation of a simple pole.
- Neither argument uses the sign of `Im z₀`. The same `π/M` bound and the same two-kick cancellation hold for an ordinary causal resonance at `M - iΓ/2`, with strength ratio `e^{+Γπ/(2M)}`. The bound is therefore not a signature of acausality. `0 < z₀.im` is copied straight from the hypothesis into the conclusion.
- Negative residue, the pair cancellation and UV finiteness, which are the distinctive Lee-Wick content, play no part in the argument.
- The `needs` theorem shows only that a world with no upper-half-plane pole has no upper-half-plane pole to reveal. That makes the hypothesis logically necessary for existence, but not the source of the content.

**3. Novelty.** I found no paper stating this for Lee-Wick partners, but the mathematical content is known in two places.
- **Control theory:** this is the zero-vibration (ZV) input shaper. Two positive impulses half a damped period apart, with an exponential strength ratio, cancel a complex pole. With pole `-ζω ± iω_d`, the spacing is `π/ω_d` and the ratio is `e^{-ζπ/√(1-ζ²)}`. This is the claimed `π/M` and `e^{-γπ/M}`, up to the sign of the damping, which sets which kick is stronger. The formula is from my own knowledge of the standard result; the search results confirm the two impulses, the half-period spacing and the pole-zero cancellation view.
  - https://code.eng.buffalo.edu/tdf/papers/acc_tut.pdf
  - https://en.wikipedia.org/wiki/Impulse_vector (two equal impulse vectors at 0° and 180°)
  - https://en.wikipedia.org/wiki/Input_shaping
  - https://arxiv.org/pdf/2010.11676
- **Zeros of polynomials:** a degree-`n` polynomial with nonnegative coefficients has no nonzero root in the sector `|arg z| < π/n`, and `1 + uⁿ` shows this is sharp. The proof is the same positive-real-part argument. Part 1 is the exponential-sum version, with degree replaced by duration. I did not find that version stated verbatim, but it is an immediate extension.
  - https://arxiv.org/pdf/2508.18478
  - https://ems.press/content/serial-article-files/50456 (credits sector results to Obrechkoff 1923 and Cowling–Thron 1954)
- **Lee-Wick papers returned:** these cover acausality and pole structure. The search summaries showed nothing on drive shaping or a minimum pulse duration.
  - https://arxiv.org/pdf/0704.1845
  - https://arxiv.org/pdf/0805.2156
  - https://arxiv.org/pdf/1812.03603

**Searches:** four web searches, covering ZV shapers and time-optimality, Lee-Wick acausality with source pulse shape, ZV pole-zero cancellation, and zero-free sectors for positive coefficients. I read search summaries, not full papers. I did not find a formal proof in the shaping literature that ZV is the shortest positive shaper.

**Verdict:** not worth keeping. It is the ZV input shaper and a classical zero-free-sector bound, restated for a pole that the hypothesis provides.
