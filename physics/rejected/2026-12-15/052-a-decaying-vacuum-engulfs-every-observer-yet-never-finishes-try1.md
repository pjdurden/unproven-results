# A decaying vacuum engulfs every observer, yet never finishes decaying if space expands faster than 10^-137 per year

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [052-a-decaying-vacuum-engulfs-every-observer-yet-never-finishes-try1.lean](052-a-decaying-vacuum-engulfs-every-observer-yet-never-finishes-try1.lean)

## Result

Take space expanding exponentially at Hubble rate H (in yr⁻¹), starting in our vacuum at time 0. Bubbles nucleate at random at rate Γ per unit four-volume, and their walls move with the world's `wallSpeed`.

The definitions are:

- **`reach w H u`**: the physical distance, measured at nucleation, from which a bubble wall gets to a given comoving observer within time u. It is the integral of wallSpeed(x)·e^(-Hx) over 0 < x ≤ u. It is written as a Lebesgue lower integral, so no regularity of the wall speed has to be assumed.
- **`engulfVol w H t`**: the four-volume of nucleation events whose bubbles have swallowed the observer by time t.
- **`survival w H t`** = exp(-Γ · engulfVol): the Poisson probability that the observer is still in the old vacuum.
- **`falseVolume w H t`** = e^(3Ht) · survival: the expected physical volume still in the old vacuum, per unit of initial volume.

The result has three parts:

1. **Every observer is doomed.** For every H > 0, the survival probability tends to 0.
2. **The old vacuum still wins.** For every H ≥ 10^-137 per year, the expected volume of old vacuum tends to infinity.
3. **Slow expansion reverses this.** There is an H₀ > 0 such that for every 0 < H < H₀, the expected volume of old vacuum tends to 0.

The present expansion rate is roughly 10^-10 per year, far above the bound in part 2. If that rate persisted, any given observer would eventually be destroyed with probability 1, while the total amount of undestroyed space grew forever. This is the mechanism familiar from eternal inflation, here obtained from the claimed decay of our own vacuum.

The exponential background, the Poisson law and bubbles of zero initial size are modelling choices built into the definitions. The expansion rate is not changed by the bubbles.

## How it follows from the hypothesis

1. **Integral.** The integral of e^(-Hx) from a to b is (e^(-Ha) - e^(-Hb))/H (`lint_exp`).
2. **Horizon.** Since walls are subluminal, reach ≤ 1/H. Reach also increases with time (`reach_le`, `reach_mono`).
3. **Walls get somewhere.** The hypothesis says the wall speed tends to 1, so it exceeds 1/2 after some time T. This gives reach(T + 1/H) ≥ e^(-HT)/(4H) (`reach_lower`).
4. **Upper bound.** By step 2, engulfVol ≤ (4π/3)(1/H)³ t (`vol_upper`).
5. **Lower bound.** If reach(U) ≥ r, then engulfVol ≥ (4π/3) r³ (t - U) for t ≥ U (`vol_lower`).
6. **Part 1.** By steps 3 and 5 the engulfing four-volume grows at least linearly. Since Γ > 0, survival tends to 0.
7. **Part 2.** From Γτ⁴ = 1 and τ ≥ 10^138, H ≥ 10^-137 gives Hτ ≥ 10, so H⁴ ≥ 10⁴ Γ. Hence Γ(4π/3)/H³ < 3H, and volume growth beats decay (`rate_small`).
8. **Part 3.** For small H, step 3 gives r = e^(-1)/(4H). The decay exponent then grows at a rate of at least K/H³, with K > 0 fixed by Γ. This exceeds 3H once H is small, so decay beats expansion.

## Why the hypothesis is needed

Part 1 needs Γ > 0. If Γ = 0, survival is identically 1 and the result fails, which is how `needs` is proved. Part 2 uses the enormous lifetime, which makes Γ tiny. Parts 1 and 3 use the claim that walls approach light speed, since walls that stayed at rest would never engulf anyone. The existence of a lower state is the one clause the proof does not use directly.

```lean
/-- Physical distance (measured at nucleation) from which a bubble wall gets to a given
comoving observer within time `u`, when space expands exponentially at Hubble rate `H`. -/
def reach (w : World) (H u : ℝ) : ℝ :=
  (∫⁻ x in Set.Ioc (0 : ℝ) u,
    ENNReal.ofReal (w.wallSpeed x * Real.exp (-(H * x)))).toReal

/-- Four-volume of the nucleation events, after time `0`, whose bubbles have engulfed a
given comoving observer by time `t`. -/
def engulfVol (w : World) (H t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, 4 * Real.pi / 3 * (reach w H (t - s)) ^ 3

/-- Poisson probability that a comoving observer is still in the old vacuum at time `t`. -/
def survival (w : World) (H t : ℝ) : ℝ :=
  Real.exp (-(w.Γ * engulfVol w H t))

/-- Expected physical volume still in the old vacuum at time `t`, per unit initial volume. -/
def falseVolume (w : World) (H t : ℝ) : ℝ :=
  Real.exp (3 * H * t) * survival w H t

/-- Every observer is eventually engulfed; nevertheless the old vacuum grows without bound
if `H ≥ 10^(-137)` per year, while for slow enough expansion it disappears. -/
def Result (w : World) : Prop :=
  (∀ H : ℝ, 0 < H → Filter.Tendsto (survival w H) Filter.atTop (nhds 0)) ∧
  (∀ H : ℝ, 1 / (10 : ℝ) ^ 137 ≤ H →
    Filter.Tendsto (falseVolume w H) Filter.atTop Filter.atTop) ∧
  (∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, 0 < H → H < H₀ →
    Filter.Tendsto (falseVolume w H) Filter.atTop (nhds 0))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict:** not worth keeping. It is the textbook criterion for false-vacuum eternal inflation with one number substituted.

**MATCH**
- The three parts in English correspond to the three conjuncts of `Result`. The modelling choices are disclosed: exponential background, Poisson law, zero initial bubble size and no back-reaction.
- `reach` is the correct physical distance at nucleation, and e^(3Ht)·survival is the correct expected volume.
- Minor looseness in the wording:
  - The title says "faster than" where Lean has ≥.
  - The title also drops "expected" from the volume statement. The body restores it.
  - "The total amount of undestroyed space grew forever" is really a statement that the expectation tends to infinity.
  - The present rate of about 10^-10 per year is commentary and does not appear in `Result`.

**FROM_WILD**
- **The theorem is generic.** For any Γ > 0 and walls approaching light speed, survival falls asymptotically as exp(-cΓt/H³), with c ≤ 4π/3. Volume growth therefore wins when H⁴ is large compared with Γ, and loses when H is small enough. This holds for any metastable vacuum, and nothing about the Higgs or the Standard Model enters.
- **The lifetime is only instantiated.** For light-speed walls the threshold is H* = (4πΓ/9)^(1/4) ≈ 1.09/τ. With τ ≥ 10^138 yr, H* is at most about 1.1 × 10^-138 per year. The quoted 10^-137 is that known threshold with the hypothesis's number inserted and roughly a factor of 9 of slack.
- **Part 2, the headline, does not need decay.** With Γ = 0 the volume is e^(3Ht), which diverges trivially. The hypothesis supplies only an upper bound on Γ, so this part says that a negligible decay rate is negligible.
- **Part 1 is close to a restatement.** A constant positive rate per four-volume, with bubbles that reach a finite distance, gives a survival probability tending to 0. That is "the vacuum will decay" in Poisson form.
- **Part 3 is the other side of the same criterion.** It gives an unspecified H₀ and no new number.
- **One clause is unused.** The existence of a lower-energy state, which is what makes the vacuum false, is not used directly in the proof, as the author admits.
- **The `needs` check is weak evidence.** Failure at Γ = 0 shows only that Part 1 needs a nonzero rate, not that the result rests on the specific wild claim.

**NOVELTY**

I searched for the Guth–Weinberg slow-transition analysis, Higgs vacuum decay against the Hubble rate, Page's decay-versus-expansion argument, and the Γ/H⁴ < 9/4π condition. I relied on search summaries: direct fetches of the Page and 1307.3536 PDFs returned unreadable binary, so I have not checked their equations.

- https://arxiv.org/pdf/2610.27319: comoving worldlines are lost at 4πΓ/(3H⁴) per e-fold, and the false-vacuum volume grows (eternal inflation) when this is below 3. This is the same criterion as Parts 2 and 3.
- https://arxiv.org/pdf/1905.05198: no eternal inflation when Γ/H⁴ > 9/4π.
- https://arxiv.org/pdf/0901.2058: Γ/H⁴ ≥ 9/4π as the condition for inflation to end successfully.
- https://arxiv.org/pdf/1609.00716: lectures stating that false-vacuum volume keeps growing despite decay, with the transition at Γ ~ H⁴.
- Guth and Weinberg, Nucl. Phys. B 212, 321 (1983), https://scilit.com/publications/c3f4d44c37a16fbf543dc508587f2d5f: the classic analysis, in which bubbles from a slow transition do not percolate.
- https://arxiv.org/abs/hep-th/0610079 (Page): applies the decay-rate-versus-volume-growth comparison to our own vacuum under present cosmic acceleration.
- https://arxiv.org/pdf/1307.3536: gives the electroweak vacuum lifetime in a cosmological-constant-dominated future, scaling with H³ and the decay rate. This is the physics of Part 1 for the Higgs case.

I did not find the specific figure "10^-137 per year" in print. It is a one-line substitution of τ into the published criterion, so it does not count as new.
