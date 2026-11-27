# A decaying vacuum's bubble wall has no top speed, and its Lorentz factor grows without bound

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [052-a-decaying-vacuum-s-bubble-wall-has-no-top-speed-and-its-lor-try2.lean](052-a-decaying-vacuum-s-bubble-wall-has-no-top-speed-and-its-lor-try2.lean)

## Result
Assume the hypothesis holds. Then the true-vacuum bubble wall behaves in two ways:

1. **Unbounded Lorentz factor.** The wall's Lorentz factor γ(t) = 1/√(1 − v(t)²) goes to infinity as time goes on. Because the wall's energy per unit area grows like γ, a bubble that is still expanding carries an ever larger energy per unit area of wall.
2. **No terminal velocity.** At every moment t there is a later moment t′ > t when the wall is strictly faster. The wall never reaches a maximum speed and never settles at a constant cruising speed.

Neither statement follows from causality alone. The model requires v < 1 at every instant. The new content is that, even so, the wall never has a fastest moment and its γ is unbounded.

## How it follows from the hypothesis
1. The hypothesis says the wall speed v(t) tends to 1. The World axioms also give 0 ≤ v(t) < 1 at every t.
2. From 0 ≤ v < 1 we get 1 − v(t)² > 0, so s(t) = √(1 − v(t)²) is strictly positive and γ(t) = 1/s(t) is well defined (`gap_pos`).
3. Square root, squaring and subtraction are continuous, and v(t) → 1, so s(t) → √(1 − 1²) = 0.
4. Take any bound b and set ε = 1/(|b|+1). Step 3 says that eventually s(t) < ε, which means s(t)(|b|+1) < 1. Then b·s(t) ≤ |b|·s(t) < 1, and since s(t) > 0 this gives b ≤ 1/s(t) = γ(t). So γ(t) → ∞ (`lorentz_tendsto`).
5. Fix a time t. Causality gives v(t) < 1. Since v → 1, eventually v(t′) > v(t). Choose T so that this holds for every t′ ≥ T, and take t′ = max(T, t+1). Then t′ > t and v(t′) > v(t) (`no_terminal`).

## Why the hypothesis is needed
Causality alone allows a wall that stays at rest: v ≡ 0. Take the toy potential, Γ = 0 and v ≡ 0. Every World axiom holds. But γ ≡ 1 does not go to infinity, and no later moment is faster than t = 0. So `Result` fails for this World (`needs`). The proof uses the hypothesis's claim that the wall accelerates toward the speed of light, which a causal wall need not do. Causality gives only the upper bound v < 1. The hypothesis makes 1 the limit of v. Together they force the speed to keep increasing forever without ever reaching 1.

```lean
/-- Lorentz factor of the true-vacuum bubble wall at time `t` after nucleation. -/
def lorentz (w : World) (t : ℝ) : ℝ := (Real.sqrt (1 - w.wallSpeed t ^ 2))⁻¹

def Result (w : World) : Prop :=
  Filter.Tendsto (lorentz w) Filter.atTop Filter.atTop ∧
  ∀ t : ℝ, ∃ t' : ℝ, t < t' ∧ w.wallSpeed t < w.wallSpeed t'
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` is a conjunction of two statements: (a) `lorentz w → ∞` and (b) for every t there is a later t′ with a strictly larger `wallSpeed`. The English adds a physical claim that `Result` does not contain: "the wall's energy per unit area grows like γ, so … an ever larger energy per unit area of wall." The formal model has no wall energy or tension at all. The phrases "never settles at a constant cruising speed" and "has no top speed" do follow from (b). Still, the English claims more than the Lean, so the answer is NO.
- **FROM_WILD.** What makes the hypothesis wild is the metastability part: a lower minimum exists, Γ > 0, and τ ≈ 10^139 yr. The proof uses none of it. It uses only the conjunct `Tendsto wallSpeed atTop (nhds 1)` together with the structural axioms `0 ≤ v < 1`. The rest is elementary analysis: if v → 1⁻ then 1/√(1−v²) → ∞, and a function that approaches its supremum without ever reaching it has no maximum. So `Result` is a corollary of one conjunct, the wall speed tending to c. That conjunct is itself the textbook part of vacuum decay (Coleman 1977), not the Standard Model metastability claim. The `needs` counterexample only shows that the conjunct is used; it does not show that the wild content is used. A bubble with Γ = 0 and the same wall profile would satisfy `Result` equally well.
- **NOVELTY.** This is standard. In the thin-wall picture the wall's worldsheet is the hyperbola |x|² − t² = R². That gives v = 1/√(1+R²/t²) → 1, so γ = √(t²+R²)/R, which is unbounded and grows roughly linearly in t. The proper acceleration is constant while v → c asymptotically. The SLAC paper calls the asymptotic approach to c "the classical result." One wrinkle: a 2022 paper argues the Coleman bubble is unstable under radial perturbations, but that does not make this result new.
- **Verdict:** not worth keeping. It is a trivial analytic corollary of a single non-wild conjunct, it is well known, and the English overclaims the energy part.
- **Search:** "Coleman fate of the false vacuum bubble wall asymptotically approaches speed of light hyperboloid Lorentz factor grows".

Sources:
- [False vacuum decay: an introductory review (arXiv:2205.03140)](https://arxiv.org/pdf/2205.03140)
- [Topics in vacuum decay, PhD thesis (arXiv:1505.06397)](https://arxiv.org/pdf/1505.06397)
- [The Signals of Doomsday I (arXiv:2501.15848)](https://arxiv.org/pdf/2501.15848)
- [SLAC-PUB-3007](https://www.slac.stanford.edu/pubs/slacpubs/3000/slac-pub-3007.pdf)
- [Instability of bubble expansion at zero temperature (arXiv:2209.00639)](https://ar5iv.labs.arxiv.org/html/2209.00639)
