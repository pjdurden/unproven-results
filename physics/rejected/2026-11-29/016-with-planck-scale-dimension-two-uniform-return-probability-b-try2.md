# With Planck-scale dimension two, uniform return-probability bounds exist exactly for dimensions between 2 and 4

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [016-with-planck-scale-dimension-two-uniform-return-probability-b-try2.lean](016-with-planck-scale-dimension-two-uniform-return-probability-b-try2.lean)

## Result

Fix a dimension d. We look for one constant C that works at every diffusion time σ > 0 in the bound

  P(σ) ≤ C · σ^(-d/2), or equivalently σ^(d/2) P(σ) ≤ C.

Flat d-dimensional space satisfies exactly this return-probability bound. In heat-kernel analysis, bounds of this kind are closely related to Nash and Sobolev inequalities of dimension d.

Suppose the spectral dimension falls to 2 at short distances and the world is four-dimensional at long distances. Then:

1. **Every d with 2 < d < 4 has a bound.** It holds at all scales. In particular, the three-dimensional bound P(σ) ≤ C σ^(-3/2) holds everywhere, from the Planck regime up to the classical regime.
2. **No d < 2 has a bound,** because diffusion over short distances returns too often.
3. **No d > 4 has a bound,** because diffusion over long distances returns too often.

So the dimensions that have a uniform bound run from 2 to 4. They include the whole open interval (2, 4) and nothing outside the closed interval [2, 4]. A world that is four-dimensional at every scale breaks claim 1, because even the bound with d = 3 fails there.

There is also a partial converse. If the short-distance limit of d_S exists and the Result holds, that limit must be exactly 2.

## How it follows from the hypothesis

1. **Rescaled log return probability.** Define L_a(σ) = a log σ + log P(σ). Then σ^a P(σ) = exp L_a(σ) (`logScaled_exp`). Changing the exponent adds a multiple of log σ: L_a = L_b + (a − b) log σ (`logScaled_shift`).
2. **Its derivative.** P' is the derivative of P and P > 0, so L_a is differentiable with L_a'(σ) = (a − d_S(σ)/2)/σ (`logScaled_deriv`). The sign of the derivative therefore depends on how d_S(σ) compares with 2a.
3. **Comparisons near 0 and near infinity.** The hypothesis d_S → 2 as σ → 0⁺ gives a δ > 0 such that, on (0, δ):
   - d_S < b whenever b > 2, and
   - d_S > b whenever b < 2 (`near_lt`, `near_gt`).

   The modelling assumption d_S → 4 gives an M with the matching comparison on [M, ∞) (`far_gt`, `far_lt`).
4. **The bound for d in (2, 4).** Take a = d/2.
   - By step 2, L_a is increasing on (0, δ] and decreasing on [M, ∞) (`mono_near`, `anti_far`).
   - L_a is continuous on the compact interval [δ, M], so it is bounded above there.
   - These three facts bound L_a on all of (0, ∞) (`bound_of`). Taking the exponential gives the heat-kernel bound (`heat_of_log`).
5. **No bound for d < 2.** Choose b strictly between d/2 and 1.
   - Near 0 we have d_S > 2b, so L_b decreases on (0, δ] and stays at least L_b(δ) there.
   - Now L_{d/2} = L_b + (d/2 − b) log σ, and the second term goes to +∞ as σ → 0.
   - So L_{d/2} exceeds any given constant at the explicit point σ = e^(−K) (`unb_near_of`), and the bound fails (`not_heat_of_unb`).
6. **No bound for d > 4.** The same argument works at large σ. It uses b strictly between 2 and d/2, the long-distance limit 4, and the point σ = e^K (`unb_far_of`).
7. **Partial converse** (`limit_is_two`). Suppose d_S has a short-distance limit L.
   - If L < 2, step 4 applied to d = (L+2)/2 < 2 gives a bound, which contradicts claim 2.
   - If L > 2, step 5 applied to some d in (2, min(L, 3)) rules out a bound that claim 1 requires.

   So L = 2.

## Why the hypothesis is needed

Take the world `w2`, which is four-dimensional at every scale (P = σ^(−2), d_S ≡ 4). There the three-dimensional bound fails: σ^(3/2) P(σ) = σ^(−1/2) is unbounded as σ → 0. Lean derives this with the argument of step 5, using d_S = 4 > 2·(7/4) near 0. So `Result` is false for `w2`.

The specific value 2 matters at both ends of the window:
- A short-distance limit above 2 removes some d in (2, 4) from the window.
- A short-distance limit below 2 adds some d < 2 to the window.

The theorem `limit_is_two` makes this exact: among worlds whose short-distance dimension has a limit, `Result` holds only when that limit is 2.

```lean
/-- Uniform heat-kernel bound of dimension `d`: one constant `C` with
`P σ ≤ C σ^(-d/2)` at every diffusion time, written as `P σ * σ^(d/2) ≤ C`. -/
def HeatBound (w : World) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → w.P σ * σ ^ (d / 2) ≤ C

/-- The dimensions admitting a uniform heat-kernel bound form the window between 2 and 4:
every `d ∈ (2,4)` admits one, no `d < 2` and no `d > 4` does. -/
def Result (w : World) : Prop :=
  (∀ d : ℝ, 2 < d → d < 4 → HeatBound w d) ∧
  (∀ d : ℝ, d < 2 → ¬ HeatBound w d) ∧
  (∀ d : ℝ, 4 < d → ¬ HeatBound w d)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English says more than `Result` does.**
  - `Result` has only three parts: a uniform bound exists for every d in (2,4), for no d < 2, and for no d > 4. It says nothing about d = 2 or d = 4.
  - The headline, "bounds exist exactly for dimensions between 2 and 4," suggests the window is settled. It isn't: the endpoints are left open, as the body itself admits.
  - The English also claims a "partial converse" (`limit_is_two`) and that `w2` fails `Result`. Neither is part of the `Result` statement or of the Hypothesis → Result implication that Lean checked. They are extra claims attached to the result.
  - The prose about Nash and Sobolev inequalities is "closely related" commentary, not something that was proved.
- **FROM_WILD fails because the result is essentially the hypothesis restated.**
  - d_S is just −2 times the log-derivative of P. So "d_S → 2 at 0 and → 4 at ∞" already means P behaves like σ^(−1±ε) near 0 and like σ^(−2±ε) at ∞.
  - Asking which exponents d make σ^(d/2)·P bounded just reads off those two exponents. The proof is single-variable calculus: work with the log, compare signs of the derivative, and use compactness on [δ, M].
  - The claimed converse (a limit other than 2 breaks `Result`) shows the two statements are nearly equivalent, which supports calling it a restatement rather than a consequence.
  - The IR half (no bound for d > 4) uses only the modelling assumption `ir_four`, not the wild hypothesis.
  - The value "2" plays no physical role. Any UV limit u would give the window (u, 4) in the same way.
  - Nothing here touches quantum gravity: no universality across programs, no dependence on how dimension is defined, no observable.
  - `w2` shows the hypothesis is formally needed, but needed only the way a premise is needed for its own reformulation.
- **The math is standard (KNOWN).**
  - Scale-dependent spectral dimension defined as the log-slope of the return probability P(σ) is the textbook definition in this literature: arXiv:1909.12207, arXiv:2005.14210, arXiv:1410.7999.
  - The link between on-diagonal heat-kernel bounds of the form P ≤ Cσ^(−d/2) and Nash or Faber–Krahn inequalities is classical: Grigor'yan's lecture notes and survey, and Kigami's results on Nash-type characterisations.
  - I didn't find this exact "window (2,4)" statement written out anywhere. Still, it is an immediate exercise once the asymptotic power laws are in hand, and the literature already uses those power laws.
- **Verdict:** not worth keeping. It's a correct but trivial reformulation, the English oversells it, and it adds nothing new about Planck-scale physics.

Sources:
- https://arxiv.org/abs/1705.05417
- https://arxiv.org/pdf/1909.12207
- https://arxiv.org/pdf/2005.14210
- https://arxiv.org/pdf/1410.7999
- https://www.math.uni-bielefeld.de/~grigor/fkreps.pdf
- https://www.math.uni-bielefeld.de/~grigor/cornell-lect.pdf
- https://par.nsf.gov/servlets/purl/10483033
