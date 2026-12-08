# A field frozen at a stable minimum cannot drive cosmic expansion

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [018-a-field-frozen-at-a-stable-minimum-cannot-drive-cosmic-expan-try1.lean](018-a-field-frozen-at-a-stable-minimum-cannot-drive-cosmic-expan-try1.lean)

## Result
Take any World that satisfies the hypothesis. Suppose its cosmological field stays at one point p for all time, and p is a local minimum of the potential, so it is a stable vacuum. Then the Hubble rate is zero at every time. A universe frozen in a stable vacuum is static Minkowski space. It cannot be an eternally expanding de Sitter universe, and its vacuum energy is exactly zero.

## How it follows from the hypothesis
1. Since φ(t) = φ(0) for all t, each component t ↦ φᵢ(t) is a constant function. So every velocity φᵢ'(t) is 0.
2. The kinetic sum ∑ φᵢ'(t)² is therefore 0. Writing φ(0) for φ(t), the Friedmann constraint becomes 3 Mpl² H(t)² = V(φ(0)).
3. φ(0) is a local minimum of V. The hypothesis forbids a local minimum with positive energy, so V(φ(0)) ≤ 0.
4. So 3 Mpl² H(t)² ≤ 0. Since Mpl > 0 and H² ≥ 0, H(t)² = 0, and so H(t) = 0.

## Why the hypothesis is needed
Without the hypothesis the conclusion fails. Take the world with no fields, V ≡ 3, Mpl = 1 and H ≡ 1. The empty field configuration is trivially constant and is a local minimum of the constant potential. The Friedmann constraint 3·1·1 = 3 holds. This is a valid eternal de Sitter solution with H = 1 ≠ 0, and only the ban on positive-energy local minima rules it out. The Klein–Gordon equation alone only makes a frozen point a critical point. It does not fix the sign of the vacuum energy there.

```lean
/-- If the cosmological trajectory is frozen for all time at a local minimum of the
potential (a stable vacuum), then the Hubble rate vanishes identically. -/
def Result (w : World) : Prop :=
  (∀ t, w.φ t = w.φ 0) → IsLocalMin w.V (w.φ 0) → ∀ t, w.H t = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` only says H(t) = 0 for every t. The English claims more:
  - "Its vacuum energy is exactly zero." This does follow (V(φ₀) = 3Mpl²H² = 0), but `Result` doesn't state it.
  - "Static Minkowski space." That is a reading of the result, not something `Result` formalises.
  - "Take any World that satisfies the hypothesis." `Result` doesn't contain the hypothesis; it only appears in the implication Hypothesis → Result.

  These are small additions, but the English says more than `Result`. Under the "if unsure, NO" rule, NO.
- **FROM_WILD:** The proof uses the hypothesis exactly once, at the single point p = φ(0), to get V(φ₀) ≤ 0. Everything else is the Friedmann constraint, which is a modelling assumption. With the velocities zero, Friedmann already gives V(φ₀) = 3Mpl²H² ≥ 0, so it already rules out AdS. The hypothesis only removes the V > 0 case, so "H = 0" is the hypothesis stated again in Hubble language. That is a one-point instantiation or restatement, not a consequence of the wild claim. The "why needed" example just shows the hypothesis isn't redundant, which is trivially true for any instantiation. The Klein–Gordon equation is never used, so the result is no deeper than the hypothesis's own wording. Also, `Result` doesn't need the minimum to be stable. With the hypothesis it is vacuous for any constant trajectory at a point with V > 0, and that is exactly the case the hypothesis forbids.
- **NOVELTY:** This is textbook. A static scalar field at a minimum gives H² = V/(3Mpl²), so a positive minimum means de Sitter and a zero minimum means Minkowski. Obied, Ooguri, Spodyneiko and Vafa (OOSV) state outright that their conjecture forbids dS vacua, which leaves only Minkowski (and AdS, but AdS can't satisfy the flat-FRW Friedmann constraint). The literature then uses this to argue that dark energy can't be a frozen cosmological constant ([1807.07451](https://arxiv.org/pdf/1807.07451), [1911.00925](https://arxiv.org/pdf/1911.00925)).
- **Search:** one query on "swampland de Sitter conjecture … frozen field Minkowski". The results confirm the conjecture's stated consequence that no dS vacua exist. Nothing presents this as a new result. Sources: [arXiv 1806.08362](https://arxiv.org/abs/1806.08362), [1807.07451](https://arxiv.org/pdf/1807.07451), [1810.05506](https://ar5iv.labs.arxiv.org/html/1810.05506), [2303.04819](https://arxiv.org/pdf/2303.04819), [1911.00925](https://arxiv.org/pdf/1911.00925).
- **Verdict:** Not worth keeping. It is a trivial restatement of the hypothesis.
