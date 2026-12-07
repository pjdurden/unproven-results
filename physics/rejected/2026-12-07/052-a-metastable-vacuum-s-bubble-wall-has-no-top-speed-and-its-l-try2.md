# A metastable vacuum's bubble wall has no top speed, and its Lorentz factor grows without bound

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [052-a-metastable-vacuum-s-bubble-wall-has-no-top-speed-and-its-l-try2.lean](052-a-metastable-vacuum-s-bubble-wall-has-no-top-speed-and-its-l-try2.lean)

## Result
Take any world where the hypothesis holds. Then:

1. **The wall never stops speeding up overall.** At every moment t, the wall will later move strictly faster than it does at t. So the wall has no maximum speed, and its speed is never constant from some time onward.
2. **The wall's Lorentz factor has no ceiling.** The Lorentz factor is γ(t) = 1/√(1 − v(t)²), where v(t) is the wall speed. For any bound M and any time T, there is a later time t ≥ T with γ(t) > M. In the thin-wall picture, the wall's energy per unit area is γσ, where σ is the wall tension. That energy therefore grows past any bound, even though the wall never reaches light speed.

## How it follows from the hypothesis
1. From the hypothesis, keep only the clause that the wall speed tends to 1. Combine it with the modelling facts that 0 ≤ v(t) < 1 for all t.
2. Lemma `wall_eventually_close`: the limit gives, for every ε > 0 and every time T, a time t ≥ T with v(t) > 1 − ε. This uses the metric form of convergence along `atTop`, applied at max(N, T).
3. Lemma `no_terminal` (part 1): fix t. Causality gives v(t) < 1, so ε = 1 − v(t) is positive. Step 2 then gives a time s ≥ t + 1 with v(s) > 1 − ε = v(t).
4. Lemma `lorentz_big`, an algebraic estimate: suppose 0 ≤ u < 1, M ≥ 1 and 1 − u < 1/(2M²). Then:
   - 0 < 1 − u² ≤ 2(1 − u), so M²(1 − u²) < 1.
   - Write s = √(1 − u²) > 0. Then (Ms)² = M²(1 − u²) < 1, so Ms < 1, which gives M < 1/s = γ(u).
5. Part 2: given M and T, set M' = max(M, 1) and ε = 1/(2M'²). Step 2 gives t ≥ T with 1 − v(t) < ε. Step 4 then gives γ(v(t)) > M' ≥ M.

## Why the hypothesis is needed
The modelling axioms in World only say that 0 ≤ v(t) < 1. They are consistent with a wall that sits at rest or settles at a fixed subluminal speed, for example a world where the wall speed is always 0. In that world the wall never speeds up, and γ stays equal to 1 forever, so both parts of the Result fail (`needs`).

What forces the wall to keep accelerating, with no bound on its energy, is the claim that the true-vacuum bubble wall tends to light speed. Causality then contributes something of its own: because the limit 1 is never reached, the approach can never stop. So the conclusion is a runaway wall, not a wall that arrives at a terminal speed.

```lean
/-- Lorentz factor of a wall moving at speed `u` (units of c). -/
def lorentz (u : ℝ) : ℝ := 1 / Real.sqrt (1 - u ^ 2)

/-- The bubble wall has no terminal speed (every speed is later strictly exceeded), and
its Lorentz factor exceeds every bound at arbitrarily late times. -/
def Result (w : World) : Prop :=
  (∀ t : ℝ, ∃ s : ℝ, t < s ∧ w.wallSpeed t < w.wallSpeed s) ∧
  (∀ M T : ℝ, ∃ t : ℝ, T ≤ t ∧ M < lorentz (w.wallSpeed t))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Parts 1 and 2 of the English say the same thing as `Result`: from every time t there is a later s with v(s) > v(t), and γ exceeds every bound at arbitrarily late times. The phrase "never constant from some time onward" is a correct consequence of part 1. The line "energy per unit area γσ grows past any bound" is extra physics that `Result` doesn't state. It is labelled as a thin-wall reading, so I'm counting it as commentary, not overclaiming. That is the only weak spot.
- **FROM_WILD.** The proof uses only one clause of the hypothesis, `Tendsto wallSpeed atTop (nhds 1)`, plus the modelling axiom `wallSpeed < 1`. It never touches the wild parts: metastability (∃φ with V φ < V v), Γ > 0, and the τ ≈ 10^139 yr lifetime. What remains is plain real analysis: a function that stays strictly below its limit can never stay at one value for good, and γ = 1/√(1−u²) → ∞ as u → 1⁻. The "wall goes to c" clause is ordinary bubble kinematics already in the literature, not the claim specific to Andreassen–Frost–Schwartz. Any bubble whose speed tends to c gives this result, whatever the potential or decay rate. So the hypothesis is used in a trivial, decorative way, and the result says nothing about whether the vacuum is false.
- **NOVELTY.** This is textbook material. Coleman–De Luccia (1980) already says the wall approaches light speed asymptotically. In the thin-wall picture the wall follows a hyperbola, γ = r/R₀ grows linearly with radius, and the proper acceleration stays constant at 1/R₀, so γ grows without bound.
  - Search: "Coleman vacuum decay bubble wall Lorentz factor grows without bound approaches speed of light".
  - Sources: [Coleman–De Luccia 1980](https://gwern.net/doc/science/physics/astronomy/1980-coleman.pdf), [arXiv:1505.06397](https://arxiv.org/pdf/1505.06397) (γ = x/R), [arXiv:2205.03140](https://arxiv.org/pdf/2205.03140) (hyperbolic trajectory), [arXiv:2501.15848](https://arxiv.org/pdf/2501.15848) (constant proper acceleration 1/R₀ for Higgs-vacuum bubbles).
- **Verdict: not worth keeping.** It is a short real-analysis exercise attached to a decorative hypothesis, and the physics conclusion is about 45 years old.
