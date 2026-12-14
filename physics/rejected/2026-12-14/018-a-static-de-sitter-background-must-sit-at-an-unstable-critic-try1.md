# A static de Sitter background must sit at an unstable critical point

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [018-a-static-de-sitter-background-must-sit-at-an-unstable-critic-try1.lean](018-a-static-de-sitter-background-must-sit-at-an-unstable-critic-try1.lean)

## Result
Suppose the cosmological background in a World is an eternally static, accelerating universe. That means the scalar fields are frozen, φ(t) = φ(0) for all t, and the Hubble rate is nonzero, H(0) ≠ 0. Then the frozen field value φ(0) is a critical point of the potential: every directional derivative ∂ᵢV vanishes there. It is also **not** a local minimum of V. So a static accelerating universe can only exist balanced on a saddle or a maximum of V. Some arbitrarily small field displacement lowers the energy, which makes the configuration tachyonically unstable. An exactly constant, stable dark energy carried by a scalar EFT background is therefore impossible.

## How it follows from the hypothesis
1. The fields are static, so each component s ↦ φ(s)ᵢ is a constant function. Its first derivative is identically zero, and so is its second derivative.
2. Put these into the Klein–Gordon equation at t = 0. The acceleration and Hubble-friction terms vanish, which leaves ∂ᵢV(φ(0)) = 0 for every i. So φ(0) is a critical point.
3. Put the zero velocities into the Friedmann constraint at t = 0. The kinetic term ½|φ'|² is zero, so 3 Mpl² H(0)² = V(φ(0)).
4. Mpl > 0 and H(0) ≠ 0, so the left side is strictly positive. Hence V(φ(0)) > 0: the static point carries positive vacuum energy.
5. If φ(0) were a local minimum of V, it would be a metastable de Sitter vacuum, i.e. a local minimum with positive energy. The hypothesis forbids exactly that. So φ(0) is not a local minimum.

## Why the hypothesis is needed
Take the World with no scalar fields, constant potential V = 3, Mpl = 1, H = 1. The Friedmann constraint holds and the background is trivially static with H ≠ 0. Its only field point is a local minimum of the constant potential, with energy 3 > 0. This is a perfectly stable de Sitter universe, so Result fails there. Without the swampland hypothesis nothing stops a static accelerating background from sitting in a stable positive-energy vacuum.

```lean
/-- The background is an eternally static universe with nonzero expansion rate. -/
def StaticDeSitter (w : World) : Prop :=
  (∀ t, w.φ t = w.φ 0) ∧ w.H 0 ≠ 0

/-- A static accelerating background sits at a critical point of `V` that is not a
local minimum (a saddle or maximum, hence unstable). -/
def Result (w : World) : Prop :=
  StaticDeSitter w →
    (∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0) ∧ ¬ IsLocalMin w.V (w.φ 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Most of the English is a faithful reading of Result. Static fields with H(0) ≠ 0 give ∂ᵢV(φ(0)) = 0 and ¬IsLocalMin. "Some arbitrarily small displacement lowers the energy" is just what "not a local minimum" means. But the English goes further than the Lean in three places:
  - **"Tachyonically unstable."** Result only says the point is not a local minimum. A degenerate saddle with a zero Hessian, such as V = c + x³, has no tachyonic mode at all. Its instability shows up only at higher order. Result does not say "tachyonic", and it does not bound the Hessian the way the refined conjecture does (min ∇∇V ≤ −c′V).
  - **"An exactly constant, stable dark energy carried by a scalar EFT background is therefore impossible."** This is stated as a general fact about physics. Result is a statement about a single `World`, and only one where the Hypothesis holds.
  - **"Unstable" for a non-minimum.** This is dynamical language. Result does not prove any dynamics, such as a perturbation actually growing.
- **From the wild part.** This is a single instantiation of the hypothesis. The critical-point half follows from the modelling assumptions alone: the Klein–Gordon equation with φ' = φ'' = 0. The positive-energy step follows from the Friedmann constraint with Mpl > 0 and H(0) ≠ 0. The hypothesis is then applied once, at the point p = φ(0): "no local minimum with V > 0", and here V > 0, so this point is not a local minimum. That is the hypothesis restated in its contrapositive, with one chosen point, plus the textbook fact that a static FRW scalar solution sits at a critical point with 3Mpl²H² = V. The `notAlways` counterexample only shows that the hypothesis is not vacuous. It does not make the deduction substantive.
- **Novelty.** This is the standard content of the refined de Sitter conjecture: de Sitter critical points are allowed only if they are unstable maxima or saddles, i.e. |∇V| ≥ cV or min(∇ᵢ∇ⱼV) ≤ −c′V. Garg–Krishnan (arXiv:1807.05193) and Ooguri–Palti–Shiu–Vafa (arXiv:1810.05506) are the works usually credited. My search results did not confirm who first proposed it, so check those two papers for attribution. The papers below state it explicitly, and the version here is weaker because it says nothing about the Hessian.
- **Search used.** "refined de Sitter swampland conjecture de Sitter critical points must be unstable tachyonic Garg Krishnan Ooguri Palti Shiu Vafa".
- **Sources:**
  - [arXiv:1811.00554](https://arxiv.org/pdf/1811.00554)
  - [JHEP06(2019)103](https://link.springer.com/10.1007/JHEP06(2019)103)
  - [Further refining the dS swampland conjecture, arXiv:1811.08889](https://arxiv.org/pdf/1811.08889)
  - [Hitchhiker's Guide to the Swampland, arXiv:2509.02632](https://arxiv.org/pdf/2509.02632)
  - [On the de Sitter swampland criterion, arXiv:1806.10999](https://arxiv.org/pdf/1806.10999)
  - [Dark energy from string theory review, arXiv:2603.25797](https://arxiv.org/pdf/2603.25797)
  - [Flux compactifications, dS vacua and the Swampland, arXiv:2203.10125](https://arxiv.org/pdf/2203.10125)
- **Verdict.** Not worth keeping. It is a near-tautological restatement of the hypothesis, the English overclaims, and the result is already known.
