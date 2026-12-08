# In a convex landscape, a universe with fields momentarily at rest has zero Hubble rate and zero vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [018-in-a-convex-landscape-a-universe-with-fields-momentarily-at-try3.lean](018-in-a-convex-landscape-a-universe-with-fields-momentarily-at-try3.lean)

## Result
Assume the scalar potential is convex on all of field space. Pick any instant at which the background fields are momentarily frozen: every field velocity φᵢ' and every field acceleration φᵢ'' is zero. At that instant the Hubble rate is exactly zero and the potential energy is exactly zero.

So a convex landscape cannot hold a universe that is static, even briefly, with frozen moduli and H > 0. Any expansion at such a moment would need fields that are actually rolling. In particular, the background can never sit in a static de Sitter phase.

## How it follows from the hypothesis
1. **Each partial derivative is zero.** Put φᵢ' = 0 and φᵢ'' = 0 into the Klein–Gordon equation at time t. This gives ∂ᵢV(φ(t)) = 0 for every i.
2. **The full gradient is zero.** Any vector can be written as Σ vᵢ eᵢ, so by linearity fderiv V(φ(t)) is the zero map.
3. **A critical point of a convex function is a global minimum.** Fix y and look at V along the segment, g(s) = V(x + s(y − x)). Convexity gives (g(s) − g(0))/s ≤ V(y) − V(x) for 0 < s < 1. The chain rule gives g'(0) = fderiv V x (y − x) = 0. As s → 0⁺ the slope tends to 0, so V(x) ≤ V(y).
4. **So φ(t) is a local minimum of V.** This is the only step that uses the hypothesis. No local minimum may have positive energy, so V(φ(t)) ≤ 0.
5. **Apply the Friedmann constraint.** With zero velocities it reads 3 Mpl² H(t)² = V(φ(t)) ≤ 0. Since Mpl > 0 and H² ≥ 0, H(t) must be 0. Putting that back into the equation gives V(φ(t)) = 0.

## Why the hypothesis is needed
Take the constant potential V = 3, which is convex and positive, with Mpl = 1 and H = 1. The fields stay at rest forever and the Klein–Gordon and Friedmann equations hold. This is eternal de Sitter expansion with H = 1 ≠ 0, so Result fails. Every point of this potential is a local minimum with V = 3 > 0, which is exactly the metastable de Sitter vacuum the hypothesis forbids. Without the hypothesis, the dynamics plus convexity only give 3 Mpl² H² = V at a global minimum, and nothing forces V or H to be zero.

```lean
/-- In a convex landscape, at any instant when all fields have zero velocity and zero
acceleration, the universe is not expanding and the vacuum energy vanishes. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V → ∀ t : ℝ,
    (∀ i, deriv (fun s => w.φ s i) t = 0) →
    (∀ i, deriv (deriv (fun s => w.φ s i)) t = 0) →
    w.H t = 0 ∧ w.V (w.φ t) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English accurately states Result. Result says: if V is convex, then at any instant when every φᵢ' and φᵢ'' is zero, H(t) = 0 and V(φ(t)) = 0. The extra lines in the English ("cannot hold a static universe with H > 0", "never in a static de Sitter phase") just restate that conclusion and don't claim more.
- **FROM_WILD: why NO.**
  - The hypothesis only enters as a statement about V. The "wild" quantum-gravity content is just "V has no local minimum with V > 0", and the proof uses it once, at a single point.
  - Everything else is known mathematics or the modelling assumptions. Frozen fields plus the Klein–Gordon equation make φ(t) a critical point. Convexity makes a critical point a global minimum, which is a textbook fact. The Friedmann equation at zero velocity gives 3Mpl²H² = V ≥ 0.
  - So the proof is: hypothesis gives V ≤ 0, Friedmann gives V ≥ 0, hence V = 0 and H = 0. The hypothesis is applied once, to the one point the model hands it.
  - Physically, "fields momentarily at rest" is just a de Sitter critical point. So the result restates the conjecture, limited to convex potentials, where every critical point is a minimum. It is weaker than the actual OOSV conjecture, which also rules out dS saddles and maxima.
  - The convexity assumption is chosen to make the restatement work. Without it, the refined conjecture already handles the general critical-point case.
  - The one non-obvious output, V = 0 exactly, comes entirely from the Friedmann equation forcing V ≥ 0 when fields are at rest. That is a modelling fact, not something the conjecture adds.
- **NOVELTY: why KNOWN.** That the dS conjecture forbids positive-V critical points (static de Sitter) is the conjecture's basic content and is discussed widely in the literature:
  - Conlon says the claim is that string theory has no de Sitter critical points ([1808.05040](https://arxiv.org/pdf/1808.05040)).
  - Denef–Hebecker–Wrase note the original bound is falsified by any positive-V critical point, including maxima and saddles ([1807.06581](https://ar5iv.labs.arxiv.org/html/1807.06581)).
  - Related: [1807.09538](https://arxiv.org/pdf/1807.09538), [2011.06597](https://arxiv.org/pdf/2011.06597).
  
  The convex special case is a trivial corollary of all this. I don't expect anyone has published it separately, and it doesn't need to be.
- **Verdict:** not worth keeping. It is a restatement of the hypothesis plus a textbook convexity fact.

Sources: [arXiv:1808.05040](https://arxiv.org/pdf/1808.05040), [arXiv:1807.06581](https://ar5iv.labs.arxiv.org/html/1807.06581), [arXiv:1807.09538](https://arxiv.org/pdf/1807.09538), [arXiv:2011.06597](https://arxiv.org/pdf/2011.06597), [arXiv:2305.01722](https://arxiv.org/pdf/2305.01722)
