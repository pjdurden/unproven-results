# With a convex potential, frozen scalar fields force a non-expanding universe with zero vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [018-with-a-convex-potential-frozen-scalar-fields-force-a-non-exp-try2.lean](018-with-a-convex-potential-frozen-scalar-fields-force-a-non-exp-try2.lean)

## Result
Suppose the scalar potential is convex: it lies on or above every one of its tangent planes, `V(y) + dV_y(x − y) ≤ V(x)`. Suppose also that the cosmological background in the World has frozen fields, meaning `φ(t) = p` for all `t`. Then the universe does not expand at any time (`H(t) = 0`), and the vacuum energy along the trajectory is exactly zero (`V(φ(t)) = 0`).

So in such a theory, frozen fields cannot drive cosmic acceleration. A static de Sitter universe is ruled out. The flat FRW Friedmann constraint also rules out a static solution with negative vacuum energy. The only static solution left is flat Minkowski space with zero vacuum energy.

## How it follows from the hypothesis
1. Since `φ(t) = p` for all `t`, each component `t ↦ φ_i(t)` is constant. Its first and second time derivatives are therefore zero everywhere.
2. Put these zero derivatives into the Klein–Gordon equation at `t = 0`. The friction and acceleration terms drop out, leaving `∂_i V(p) = dV_p(e_i) = 0` for every basis vector `e_i`.
3. Write any vector as `v = Σ v_i e_i`. By linearity, `dV_p(v) = 0` for all `v`, so `p` is a critical point.
4. Convexity (the tangent-plane inequality at `p`) together with `dV_p = 0` gives `V(p) ≤ V(x)` for every `x`. So `p` is a global minimum, and in particular a local minimum.
5. **Hypothesis:** no local minimum has positive vacuum energy. Therefore `V(p) ≤ 0`.
6. The Friedmann constraint at any time `t`, with zero kinetic energy, reads `3 Mpl² H(t)² = V(p)`. The left side is `≥ 0` and the right side is `≤ 0`. So `Mpl² H(t)² = 0`, and since `Mpl > 0`, `H(t) = 0`. Then `V(φ(t)) = V(p) = 3 Mpl² H(t)² = 0`.

## Why the hypothesis is needed
Take `n = 0` with constant potential `V = 3`, `Mpl = 1`, `H ≡ 1` and the trivial frozen trajectory. All the World axioms hold. A constant potential is convex, since its derivative is zero and the tangent-plane inequality reads `3 ≤ 3`. The fields are frozen. Yet the universe expands at `H = 1`: this is an exact static de Sitter solution. Only the hypothesis excludes it, because the frozen point is a positive-energy minimum. Without the hypothesis, the conclusion `H = 0` fails.

The argument uses all three ingredients:
- **The Klein–Gordon equation** turns "frozen" into "critical point."
- **Convexity** turns "critical point" into "minimum."
- **The Friedmann constraint** turns "`V ≤ 0`" into "no expansion" and also excludes the negative-energy side.

```lean
/-- For a potential lying above its tangent planes (convex), any cosmological background
whose fields are frozen at a single point must be static Minkowski space: zero Hubble rate
and zero vacuum energy at all times. -/
def Result (w : World) : Prop :=
  (∀ x y : Fin w.n → ℝ, w.V y + fderiv ℝ w.V y (x - y) ≤ w.V x) →
  (∃ p : Fin w.n → ℝ, ∀ t, w.φ t = p) →
  ∀ t, w.H t = 0 ∧ w.V (w.φ t) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English "Result" section says what the Lean `Result` says: a convex potential plus fields frozen at a point `p` give `H(t) = 0` and `V(φ(t)) = 0` for all `t`. The extra sentences ("a static de Sitter universe is ruled out", "Friedmann also rules out negative vacuum energy", "only Minkowski is left") are restatements of `H = 0 ∧ V = 0`, not new claims. One minor point: the English summary doesn't say clearly that the result depends on the hypothesis ("in such a theory"). The derivation section does make that clear, so I'm not counting it as a mismatch.
- **FROM_WILD: NO. The hypothesis is only applied to one case.**
  - The modelling assumptions do almost all the work. The Klein–Gordon equation turns "frozen" into "critical point". Convexity, which is assumed in `Result` and is standard maths, turns "critical point" into "global minimum". The Friedmann equation with zero kinetic energy gives `3Mpl²H² = V(p)`.
  - That alone already shows `V(p) ≥ 0`, so the negative-energy case is excluded without the hypothesis.
  - The hypothesis is used once, to remove the single remaining case: a static de Sitter solution sitting at a minimum. A frozen solution with positive `V` at a convex minimum is a metastable de Sitter vacuum, which is exactly what OOSV's conjecture says by definition. So the result is "there is no dS vacuum, therefore this particular dS vacuum doesn't exist", plus standard Friedmann algebra.
  - Convexity is needed only so that a critical point counts as a local minimum. It doesn't connect to any of the conjecture's physics.
  - The "why the hypothesis is needed" counterexample (constant `V = 3`) is the textbook static dS solution. Its only job is to show the hypothesis gets instantiated.
  - The result also doesn't touch the actually wild consequence ("dark energy must evolve"). It says nothing about rolling solutions, the gradient bound `|∇V| ≥ cV`, or observations.
- **NOVELTY: KNOWN.** That the conjecture forbids static de Sitter solutions with frozen moduli at a minimum is the conjecture's defining content, stated in OOSV itself and in the follow-up literature. The convexity condition and the flat-FRW Friedmann bookkeeping are standard textbook material. My one search didn't find this exact convex/frozen formulation written down, but that's because it's too trivial to state, not because it's new.
- **Searches:** one query, "swampland de Sitter conjecture no metastable de Sitter vacuum frozen scalar field Minkowski only static solution convex potential". It returned the core conjecture papers and nothing that frames this specific result as new.
  - [Obied et al., De Sitter Space and the Swampland (1806.08362)](https://arxiv.org/abs/1806.08362)
  - [The quantum swampland (1809.04512)](https://arxiv.org/pdf/1809.04512)
  - [Distance and de Sitter Conjectures on the Swampland (1810.05506)](https://ar5iv.labs.arxiv.org/html/1810.05506)
  - [Runaway Quintessence, Out of the Swampland (1810.08634)](https://arxiv.org/pdf/1810.08634)
  - [Holography and the Swampland (2512.14389)](https://arxiv.org/pdf/2512.14389)
- **Verdict:** Discard. It applies the hypothesis to a single case and adds standard Friedmann algebra. It is not a consequence of the wild part of the hypothesis.
