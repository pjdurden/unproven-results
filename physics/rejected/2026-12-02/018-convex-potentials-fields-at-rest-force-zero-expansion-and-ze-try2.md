# Convex potentials: fields at rest force zero expansion and zero vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [018-convex-potentials-fields-at-rest-force-zero-expansion-and-ze-try2.lean](018-convex-potentials-fields-at-rest-force-zero-expansion-and-ze-try2.lean)

## Result
Suppose the scalar potential V is convex on all of field space. Pick any moment t at which the cosmological background has every field momentarily at rest, so each field has zero velocity and zero acceleration. Then at that moment the Hubble rate is exactly zero, H(t) = 0, and the vacuum energy is exactly zero, V(φ(t)) = 0. So in a convex landscape a frozen field configuration can never drive accelerated expansion. Every equilibrium of the cosmology is flat Minkowski space with no cosmological constant.

## How it follows from the hypothesis
1. **Fields at rest sit at a critical point.** At time t we have φᵢ' = 0 and φᵢ'' = 0. The Klein–Gordon equation then reduces to ∂ᵢV(φ(t)) = 0 for every i.
2. **The whole gradient vanishes.** Write any vector v as Σᵢ vᵢ eᵢ and use linearity. This gives dV(φ(t)) v = 0 for every v.
3. **A critical point of a convex function is a minimum.** Fix any q and restrict V to the segment g(s) = V(p + s(q − p)), where p = φ(t). By the chain rule, g'(0) = dV_p(q − p) = 0. Convexity gives g(s) ≤ (1 − s)V(p) + sV(q) for s in (0,1). So the difference quotient (g(s) − g(0))/s is at most V(q) − V(p). Letting s → 0⁺, this quotient tends to g'(0) = 0, so 0 ≤ V(q) − V(p). Therefore p is a global minimum, and in particular a local minimum.
4. **Apply the hypothesis.** The point p is a local minimum of V, and the swampland hypothesis forbids such a point from having positive energy. So V(p) ≤ 0.
5. **Use the Friedmann constraint.** With all velocities zero, it reads 3 Mpl² H² = V(p). The left side is ≥ 0, so V(p) ≥ 0, which gives V(p) = 0. Since Mpl > 0, it follows that H(t)² = 0, so H(t) = 0.

## Why the hypothesis is needed
Take one scalar field with the constant potential V ≡ 3 and Mpl = 1. Let the field sit at φ ≡ 0 with H ≡ 1. The potential is convex, Klein–Gordon holds because the gradient and all derivatives vanish, and Friedmann holds because 3·1·1 = 0 + 3. The field is at rest at every moment, yet H = 1 ≠ 0 and V = 3 ≠ 0. This is exactly a stable de Sitter vacuum, which is what the hypothesis forbids. Without the hypothesis, the Result fails.

```lean
/-- In a convex potential, any instant at which all fields are at rest (zero velocity and
zero acceleration) has zero Hubble rate and zero vacuum energy. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V →
    ∀ t : ℝ, (∀ i : Fin w.n, deriv (fun s => w.φ s i) t = 0 ∧
                deriv (deriv (fun s => w.φ s i)) t = 0) →
      w.H t = 0 ∧ w.V (w.φ t) = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` is close to the English, but the English claims a bit more.
  - "A frozen field configuration can never drive accelerated expansion" and "every equilibrium of the cosmology is flat Minkowski space" go beyond what `Result` says. `Result` only says H(t)=0 and V(φ(t))=0 at one instant where the fields are at rest. It says nothing about equilibria lasting over time or about the global geometry. You can reach the "Minkowski" reading by applying the result at every t, but `Result` doesn't state that.
  - The "Why the hypothesis is needed" section says "one scalar field", but the Lean witness `notAlways` uses n=0, so there are no fields at all.
  - These differences are small. But the rules say to answer NO when unsure, so NO.
- **FROM_WILD:** The proof uses the hypothesis only as a direct instantiation.
  - Fields at rest give a critical point through Klein–Gordon, which is just a modelling assumption. A critical point of a convex C¹ function is a global minimum, which is standard maths. The hypothesis is then applied word for word: "no local min with V>0" gives V ≤ 0. Friedmann, another modelling assumption, gives V ≥ 0.
  - So the hypothesis is used exactly once, as stated, at a point that convexity has already made a minimum. The physical content reduces to the textbook fact that a static FRW solution with a scalar at rest at a minimum is de Sitter with H² = V/3Mpl². The result just reads that fact backwards.
  - The convexity assumption is artificial. It removes de Sitter maxima and saddles from the picture. Those are the cases where the actual OOSV conjecture (|∇V| ≥ cV/Mpl) has real bite, so the question becomes a trivial one.
  - There is also an asymmetry. The conclusion V = 0 depends on the hypothesis, but H = 0 then follows from Friedmann alone. Even the "wild" part of the conclusion is just "no dS minimum ⇒ no static dS", which is the hypothesis restated.
- **NOVELTY:** "No dS minima ⇒ no static de Sitter background" is what the conjecture means by definition. The OOSV paper (1806.08362) and every later review states it. The convexity angle has been discussed: arXiv:1901.08137 covers convex effective potentials and the dS conjecture, and the refined conjecture papers discuss dS maxima versus minima. I found no paper stating this exact Lean lemma, but its content is standard and immediate, so I'm calling it known.
- **Verdict:** not worth keeping. It is a near-tautological restatement under an assumption (convexity) that removes the cases physicists actually argue about.

Sources:
- [arXiv:1806.08362 (OOSV)](https://arxiv.org/abs/1806.08362)
- [A brief remark on convexity of effective potentials and de Sitter Swampland conjectures (arXiv:1901.08137)](https://arxiv.org/pdf/1901.08137)
- [Higgs potential near-criticality from a de Sitter swampland-like condition (arXiv:1902.04559)](https://arxiv.org/abs/1902.04559v2)
- [Racetrack Potentials and the de Sitter Swampland Conjectures (arXiv:1811.05463)](https://arxiv.org/pdf/1811.05463)
- [The de Sitter swampland conjecture and supersymmetric AdS vacua (arXiv:1808.05040)](https://arxiv.org/pdf/1808.05040)
- [Asymptotic Accelerated Expansion in String Theory and the Swampland (arXiv:2209.11821)](https://arxiv.org/pdf/2209.11821)
