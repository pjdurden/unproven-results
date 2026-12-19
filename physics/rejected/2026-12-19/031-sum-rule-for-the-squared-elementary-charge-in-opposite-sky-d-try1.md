# Sum rule for the squared elementary charge in opposite sky directions

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [031-sum-rule-for-the-squared-elementary-charge-in-opposite-sky-d-try1.lean](031-sum-rule-for-the-squared-elementary-charge-in-opposite-sky-d-try1.lean)

## Result
Take any world where α has a true dipole. Look at the elementary charge e(n) implied by α in sky direction n, from α = e²/(4π ε₀ ħ c). Then two things hold together:

1. **Sum rule:** e(n)² + e(−n)² is the same number for every pair of opposite directions on the sky. Opposite directions always share one fixed total, even though each one alone varies.
2. **Anisotropy:** there is a direction n where e(n) ≠ e(−n). So the charge really differs between opposite points on the sky.

## How it follows from the hypothesis
1. If n is a unit vector, so is −n (`unit_neg`). Also, n · d flips sign when n does: (−n)·d = −(n·d) (`dot_neg_left`).
2. On unit directions the square root in `World.charge` can be removed. The quantity inside, 4π ε₀ ħ c α(n), is positive, so e(n)² = 4π ε₀ ħ c α(n) (`charge_sq`).
3. Put in the dipole law α(n) = α₀(1 + A n·d) and use step 1 for −n. Then e(n)² + e(−n)² = 4π ε₀ ħ c α₀ [(1 + A n·d) + (1 − A n·d)] = 8π ε₀ ħ c α₀. This does not depend on n, which gives the sum rule.
4. For anisotropy, take n = d, the dipole axis. Suppose e(d) = e(−d). Squaring both sides and using steps 2 and 3 with d·d = 1 gives 4π ε₀ ħ c α₀ (1 + A) = 4π ε₀ ħ c α₀ (1 − A). So (4π ε₀ ħ c) α₀ A = 0. The prefactor and α₀ are positive, so A = 0. That contradicts the nonzero dipole amplitude.

## Why the hypothesis is needed
In the standard world, α is the same in every direction (1/137 everywhere). There the implied charge is identical in all directions, so no direction has e(n) ≠ e(−n), and Result fails. The cancellation in step 3 also depends on the variation being exactly a dipole (odd under n ↦ −n). With a quadrupole-type variation such as α(n) proportional to 1 + (n₀)², the sum rule would fail.

```lean
/-- Squared implied charges in opposite directions always add to the same total,
and the charge is not the same in some pair of opposite directions. -/
def Result (w : World) : Prop :=
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
    w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2) ∧
  ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claims two things: e(n)² + e(−n)² is the same for every pair of opposite directions, and e(n) ≠ e(−n) for some n. Result states exactly those two things and nothing more. The step-by-step explanation matches what the formal statement implies.
- **Why FROM_WILD is NO.** In this model e(n)² is just α(n) times the fixed positive number 4π ε₀ ħ c. Taking the square root changes nothing. So the "sum rule" is really α(n) + α(−n) = 2α₀ multiplied by a constant. That follows directly from how a dipole is defined: the n·d term is odd under n ↦ −n, so it cancels when you add opposite directions.
  - The anisotropy part is just A ≠ 0 rewritten. At n = d you get α(d) − α(−d) = 2α₀A, which is nonzero.
  - So Result is the hypothesis restated through a fixed rescaling. The wild physics (α actually varying across space) adds nothing. The proof only uses the algebraic form α₀(1 + A n·d), and "e(n)" is a name for √(constant·α), not a new physical quantity.
  - Because the model holds ε₀, ħ and c fixed, any change in α is booked as a change in e by definition. That is a modelling choice, not a consequence. Physically only the dimensionless α is meaningful, so a "charge sum rule" says nothing beyond "α has a dipole."
  - In short, there is no new prediction or constraint here.
- **Novelty.** Separating a dipole from the monopole by adding values at opposite directions is standard practice in harmonic analysis of sky maps. Webb et al. already describe the anisotropy in pole versus anti-pole terms, and say future measurements aimed at the pole and anti-pole directions would be the most sensitive. Calling e² ∝ α a "sum rule" is a relabelling of known mathematics.
- **Search.** I ran one query: "fine-structure constant dipole Webb 2010 variation elementary charge opposite directions α(n)+α(-n)". It confirmed the 4.2σ dipole and the pole/anti-pole framing. It turned up nothing that presents this sum rule as a separate result, because it is trivial.
  - Sources: [arXiv:1008.3907](https://arxiv.org/abs/1008.3907), [ar5iv version](https://ar5iv.arxiv.org/html/1008.3907), [PRL 107, 191101](https://link.aps.org/doi/10.1103/PhysRevLett.107.191101), [King et al. 2012, arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf)
- **Verdict.** Discard. It is a decorative restatement of the hypothesis.
