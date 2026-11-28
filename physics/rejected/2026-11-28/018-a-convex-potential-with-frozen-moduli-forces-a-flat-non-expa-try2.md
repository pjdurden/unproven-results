# A convex potential with frozen moduli forces a flat, non-expanding universe

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [018-a-convex-potential-with-frozen-moduli-forces-a-flat-non-expa-try2.lean](018-a-convex-potential-with-frozen-moduli-forces-a-flat-non-expa-try2.lean)

## Result
Take any World whose scalar potential `V` is convex on field space. Suppose its cosmological background is static, meaning every scalar field holds the same value at all times. Then the Hubble rate is zero at every time, and the vacuum energy at the frozen field value is exactly zero. So a World with a convex potential has no eternally expanding de Sitter background with fixed moduli. Any such static background is Minkowski space.

## How it follows from the hypothesis
1. **Static fields have zero velocity and zero acceleration.** If `φ(t) = φ(0)` for all `t`, each component `t ↦ φᵢ(t)` is constant. So `φᵢ' = 0` and `φᵢ'' = 0` everywhere.
2. **The Klein–Gordon equations then force a critical point.** With `φ'' = φ' = 0`, the KG equation at `t = 0` reduces to `∂ᵢV(φ(0)) = 0` for every `i`. Writing any direction as `d = ∑ dᵢ eᵢ` and using linearity gives `DV(φ(0)) d = 0` for all `d`.
3. **For a convex potential, every critical point is a minimum.** Fix `y`, set `p = φ(0)`, and let `g(s) = V(p + s(y − p))`. By the chain rule, `g'(0) = DV(p)(y − p) = 0`. Convexity gives `V(p + s(y − p)) ≤ (1 − s)V(p) + sV(y)` for `s ∈ (0,1)`. So every difference quotient `(g(s) − g(0))/s` is at most `V(y) − V(p)`. As `s → 0⁺` these quotients tend to `g'(0) = 0`, so `V(p) ≤ V(y)`. This makes `p` a global minimum of `V`, and hence a local minimum.
4. **The hypothesis says this minimum cannot have positive energy.** No local minimum of `V` is positive, so `V(p) ≤ 0`.
5. **The Friedmann constraint finishes the argument.** With zero kinetic energy, `3 Mpl² H(t)² = V(p) ≤ 0`. Since `Mpl > 0` and `H² ≥ 0`, this forces `H(t)² = 0`, so `H(t) = 0`. Putting this back into the constraint gives `V(p) = 0`.

## Why the hypothesis is needed
Take one scalar field with constant potential `V ≡ 3`, `Mpl = 1`, the field frozen at `φ ≡ 0`, and `H ≡ 1`. This is a valid World:
- The potential is convex.
- The KG equations hold because the gradient is zero.
- The Friedmann constraint reads `3 = 0 + 3`.

It is an eternal de Sitter universe with frozen moduli and `H = 1 ≠ 0`, so Result fails. In this world every point is a positive local minimum, and the hypothesis is exactly what rules it out. The cosmological equations are essential to the argument. KG turns "static" into "critical point", and Friedmann turns "non-positive vacuum energy" into "zero expansion rate".

```lean
/-- Static de Sitter no-go for convex potentials: if the scalar potential is convex and the
cosmological background has frozen moduli, then the universe does not expand (`H ≡ 0`) and
the vacuum energy at the frozen point vanishes. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V → (∀ t, w.φ t = w.φ 0) →
    ∀ t, w.H t = 0 ∧ w.V (w.φ 0) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the same thing as Result: if V is convex and the moduli are frozen, then H(t) = 0 for every t and V(φ(0)) = 0. "Any such static background is Minkowski" just restates that. One quibble: the "Result" paragraph doesn't say the hypothesis is assumed. The derivation section makes clear the claim is Hypothesis → Result, so I'm not counting it against the match.
- **FROM_WILD.** The hypothesis does very little here. If the moduli are frozen, the Klein–Gordon equations make φ(0) a critical point of V. For a convex V, any critical point is a global minimum, which is standard math. A static FRW background sitting at a critical point with V > 0 is exactly a de Sitter vacuum (Friedmann gives 3Mpl²H² = V). So Result is the no-dS-minimum hypothesis applied once, to one point. Convexity only turns "critical point" into "minimum", and Friedmann only turns V ≤ 0 into H = 0 and V = 0. Nothing beyond the bare statement of the conjecture is used: no rolling, no slope bound, no dark-energy dynamics. It is a special case or restatement, not a consequence that depends on the wild part.
- **NOVELTY.** This is known. Kobakhidze (arXiv:1901.08137) gives this convexity argument: for a convex effective potential, forbidding dS minima already forbids dS critical points, which is what makes the strong conjecture hold. Andriot and Roupec (arXiv:1811.08889) note that the original conjecture rules out any positive extremum, so it rules out any static dS solution. That 3Mpl²H² = V(φ₀) holds for a constant scalar field is textbook FRW.
- **Verdict:** don't keep. It's a dressed-up instance of the hypothesis, and the convexity step is already in the literature.
- **Search:** "swampland de Sitter conjecture no de Sitter critical point convex potential static solution Minkowski". Results:
  - [arXiv:1901.08137 – convexity of effective potentials and dS swampland conjectures](https://arxiv.org/pdf/1901.08137)
  - [arXiv:1811.08889 – Further refining the dS swampland conjecture](https://arxiv.org/pdf/1811.08889)
  - [arXiv:1808.05040](https://arxiv.org/pdf/1808.05040)
  - [arXiv:1902.04559](https://arxiv.org/abs/1902.04559v2)
