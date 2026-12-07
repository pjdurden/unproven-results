# Any de Sitter equilibrium of the cosmological background is an unstable critical point

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [018-any-de-sitter-equilibrium-of-the-cosmological-background-is-try3.lean](018-any-de-sitter-equilibrium-of-the-cosmological-background-is-try3.lean)

## Result
Take a World and a moment t₀ where the Hubble rate is nonzero. Suppose the background scalar fields are at rest and not accelerating at that moment (φᵢ'(t₀) = 0 and φᵢ''(t₀) = 0 for every i). Then three things hold:

1. The expansion rate fixes the vacuum energy: V(φ(t₀)) = 3 Mpl² H(t₀)².
2. The field point is a critical point of the potential: ∇V(φ(t₀)) = 0.
3. That critical point is not a local minimum. For every ε > 0 there is a field value q with |q − φ(t₀)| < ε and V(q) < V(φ(t₀)).

So any moment where the cosmology looks like de Sitter, with the fields at rest and the universe expanding or contracting, sits on a saddle or a maximum of V. Field values with strictly lower vacuum energy lie arbitrarily close.

## How it follows from the hypothesis
1. Apply the Klein–Gordon equation at t₀. The terms φᵢ'' and 3Hφᵢ' are zero, so fderiv V (φ(t₀)) (eᵢ) = 0 for every basis vector eᵢ.
2. Write any x in ℝⁿ as x = Σᵢ xᵢ eᵢ. The derivative is linear, so it is zero on every x. The full derivative is therefore zero, and φ(t₀) is a critical point.
3. Apply the Friedmann constraint at t₀. The kinetic sum Σ φᵢ'² is zero, so 3 Mpl² H² = V(φ(t₀)).
4. Since Mpl > 0 and H(t₀) ≠ 0, the product 3 Mpl² H(t₀)² is positive. So V(φ(t₀)) > 0.
5. Suppose some ε-ball around φ(t₀) had no point with lower V. Then V(φ(t₀)) ≤ V(q) for every q in that ball. By `Metric.eventually_nhds_iff`, φ(t₀) would be a local minimum of V, and by step 4 its value is positive. The hypothesis forbids exactly this, so every ε-ball contains a point with lower energy.

## Why the hypothesis is needed
Take the World with no scalar fields (n = 0), constant potential V = 3, Mpl = 1 and H = 1. This is an exact static de Sitter universe. It satisfies Klein–Gordon and Friedmann, and at t₀ = 0 the field is at rest with H ≠ 0. But V is constant, so no field value has lower energy, and conclusion 3 fails.

Conclusions 1 and 2 come from the equations of motion alone. Only the hypothesis turns this de Sitter equilibrium from a possibly stable vacuum into an unstable critical point.

```lean
/-- De Sitter equilibria are unstable: whenever the background field is momentarily at rest
and unaccelerated while the universe expands or contracts (`H ≠ 0`), the field sits at a
critical point of `V` with vacuum energy `3 Mpl² H²`, and arbitrarily close to it there are
field values of strictly lower potential energy. -/
def Result (w : World) : Prop :=
  ∀ t₀ : ℝ, w.H t₀ ≠ 0 →
    (∀ i, deriv (fun s => w.φ s i) t₀ = 0 ∧ deriv (deriv (fun s => w.φ s i)) t₀ = 0) →
      w.V (w.φ t₀) = 3 * w.Mpl ^ 2 * w.H t₀ ^ 2 ∧
      fderiv ℝ w.V (w.φ t₀) = 0 ∧
      ∀ ε > 0, ∃ q, dist q (w.φ t₀) < ε ∧ w.V q < w.V (w.φ t₀)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what `Result` says. Conclusion 1 is V(φ(t₀)) = 3Mpl²H², conclusion 2 is ∇V = 0, and conclusion 3 is that every ε-ball holds a point with lower V. There are two small looseness points, and neither is overclaiming. "Saddle or a maximum" really means "a critical point that is not a local minimum", which also covers degenerate cases such as inflection-type points. And `dist` on `Fin n → ℝ` is the sup metric, not the Euclidean norm that |·| suggests. Neither changes the content of the claim.
- **From wild: NO.** Conclusions 1 and 2 come only from the modelling assumptions (Klein–Gordon and Friedmann at a static moment). That a static FRW moment with H ≠ 0 sits at a critical point with V = 3Mpl²H² is textbook cosmology. Conclusion 3 is the hypothesis applied to the single point p = φ(t₀). The hypothesis says no point with V > 0 is a local minimum, and the result says this particular point with V > 0 is not a local minimum. Step 5 just unfolds `IsLocalMin` into its ε-ball form. So the result is a special case of the hypothesis plus standard equations of motion. The counterexample with constant V = 3 only shows the hypothesis is not redundant. It does not show the result adds anything to it.
- **Novelty: KNOWN.** That positive-energy critical points must be unstable is a known consequence of the de Sitter conjecture. The refined conjecture of Ooguri–Palti–Shiu–Vafa states it in a stronger, quantitative form: at a critical point with V > 0, the smallest Hessian eigenvalue satisfies min ∇∇V ≤ −c′V/Mpl². That bounds the tachyonic direction, which is much more than "not a local minimum". Agrawal–Obied discuss unstable dS critical points explicitly under the refined conjecture. The formalized result is a weaker, purely qualitative version of material already in the literature.
- **Verdict:** not worth keeping. It is the hypothesis restated at a point, combined with standard FRW kinematics.
- **Search run:** "refined de Sitter swampland conjecture critical points unstable Hessian negative eigenvalue Ooguri Palti Shiu Vafa".

Sources:
- [Ooguri, Palti, Shiu, Vafa, "Distance and de Sitter Conjectures on the Swampland" (arXiv:1810.05506)](https://arxiv.org/pdf/1810.05506)
- [arXiv:1811.00554](https://arxiv.org/pdf/1811.00554)
- [JHEP06(2019)103](https://link.springer.com/10.1007/JHEP06(2019)103)
- [arXiv:1811.08889](https://arxiv.org/abs/1811.08889v2)
- [Phenomenological Consequences of the Refined Swampland Conjecture (arXiv:1810.06532)](https://arxiv.org/pdf/1810.06532)
- [Flux Compactifications, dS Vacua and the Swampland (arXiv:2203.10125)](https://arxiv.org/pdf/2203.10125)
