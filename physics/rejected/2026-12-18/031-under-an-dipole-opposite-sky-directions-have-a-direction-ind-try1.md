# Under an α dipole, opposite sky directions have a direction-independent sum of squared elementary charges

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [031-under-an-dipole-opposite-sky-directions-have-a-direction-ind-try1.lean](031-under-an-dipole-opposite-sky-directions-have-a-direction-ind-try1.lean)

## Result
Suppose the fine-structure constant α has a true dipole across the sky. Then the elementary charge e(n) = √(4π ε₀ ħ c α(n)), inferred from absorbers in sky direction n, satisfies two things:

1. **Sum rule for opposite directions.** For any two directions n and m on the celestial sphere,
   e(n)² + e(−n)² = e(m)² + e(−m)².
   So when you add the squared charges seen in two opposite directions, you get the same number for every axis on the sky.
2. **Parity violation.** There is a direction n where the charge differs from the charge in the opposite direction: e(n) ≠ e(−n).

Put together, the charge differs from place to place on the sky, but it always does so in pairs that cancel. Any surplus looking one way is exactly matched by a deficit looking the opposite way.

## How it follows from the hypothesis
1. **Reflection keeps unit length.** If n is a unit vector, so is −n.
2. **Reflection flips the projection.** (−n)·d = −(n·d).
3. **Squared charge is proportional to α.** On unit directions α > 0. Since ε₀, ħ, c and π are all positive, the quantity under the square root is positive. Squaring therefore gives e(n)² = 4π ε₀ ħ c · α(n).
4. **The dipole terms cancel.** The dipole law gives α(n) = α₀(1 + A n·d) and α(−n) = α₀(1 − A n·d). Adding them gives α(n) + α(−n) = 2α₀. So e(n)² + e(−n)² = 4π ε₀ ħ c · 2α₀, the same for every unit n. That proves the sum rule.
5. **The charge differs along the axis.** Take n = d. Suppose e(d) = e(−d). Squaring both sides and using step 3 gives 4π ε₀ ħ c · α₀(1 + A) = 4π ε₀ ħ c · α₀(1 − A). That means (4π ε₀ ħ c) · α₀ · A = 0. This is impossible, because the prefactor is positive, α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Take a world where α is the same constant in every direction. There, e(n) = e(−n) for every n, so the second half of the Result fails. The dipole, specifically its nonzero amplitude A, is what makes the charge differ between opposite directions. The exact cancellation of the dipole term between n and −n is what forces the sum rule.

```lean
/-- The direction-dependent elementary charge has a universal antipodal sum of squares,
yet differs between some pair of opposite sky directions. -/
def Result (w : World) : Prop :=
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
     w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge m ^ 2 + w.charge (-m) ^ 2) ∧
  ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two numbered claims match Result: (1) e(n)² + e(−n)² is the same for every unit axis, and (2) some unit n has e(n) ≠ e(−n). The English summary goes further than Result in two places. "The charge differs from place to place on the sky" claims more than Result's single antipodal pair. "Any surplus looking one way is exactly matched by a deficit looking the opposite way" is true only for e², not for e: since √ is concave, e(n) + e(−n) is not constant. A reader would take "the charge" to mean e. The headline "Under an α dipole" is also only a conditional framing; Result itself does not contain the dipole. I'm unsure enough here to answer NO.
- **FROM_WILD.** Result just restates the hypothesis.
  - The sum rule says the n·d term is odd under n → −n, so it cancels in α(n) + α(−n) = 2α₀. That is a basic property of any pure dipole.
  - The parity half just reads A ≠ 0 back out.
  - Moving from α to e² is multiplication by the positive constant 4πε₀ħc. That constant comes from the modelling assumptions, with c, ħ and ε₀ held fixed by fiat. Putting the whole variation into e is an arbitrary choice and not physically meaningful, because only the dimensionless α is observable. So "the elementary charge varies" adds a units-convention assumption, not physics.
  - Nothing in Result depends on α actually varying in nature. It is the definition of a dipole, scaled by a constant.
- **NOVELTY.** That a dipole is antisymmetric, with Δα/α of opposite sign at the pole and anti-pole, is built into the Webb et al. dipole fit itself. Their papers and a later review discuss it explicitly: α is smaller in one sky direction and larger in the opposite one, and future measurements should target the pole and anti-pole. Rewriting it in terms of e² is not a new result.
- **Verdict:** not worth keeping. It is a trivial algebraic consequence of the dipole parametrization, plus a choice of units.
- **Search:** "fine-structure constant dipole Webb antipodal directions opposite sign Δα/α".

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907) ([ar5iv](https://ar5iv.labs.arxiv.org/html/1008.3907))
- [King et al., arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Implication of Spatial and Temporal Variations of α, arXiv:1504.02050](https://arxiv.org/pdf/1504.02050)
- [Planck intermediate results XXIV, arXiv:1406.7482](https://arxiv.org/pdf/1406.7482)
- [Cameron & Pettitt, arXiv:1207.6223](https://arxiv.org/pdf/1207.6223)
- [Updated constraints on spatial variations of α, arXiv:1603.04498](https://arxiv.org/pdf/1603.04498)
- [Physics World report](https://physicsworld.com/a/changes-spotted-in-fundamental-constant/)
