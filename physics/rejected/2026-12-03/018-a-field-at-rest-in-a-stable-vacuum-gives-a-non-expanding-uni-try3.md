# A field at rest in a stable vacuum gives a non-expanding universe with zero vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [018-a-field-at-rest-in-a-stable-vacuum-gives-a-non-expanding-uni-try3.lean](018-a-field-at-rest-in-a-stable-vacuum-gives-a-non-expanding-uni-try3.lean)

## Result
Take any moment t at which the cosmological scalar fields sit at a local minimum of the potential and have zero velocity. Then at that moment three things hold:
1. The Hubble rate is zero, H(t) = 0, so the universe is not expanding.
2. The vacuum energy is exactly zero, V(φ(t)) = 0.
3. Every field has zero acceleration, φᵢ''(t) = 0.

So a field resting in a stable vacuum cannot drive expansion of any kind, accelerating or not. The only state of rest in a stable vacuum is an instant of Minkowski space with zero cosmological constant.

## How it follows from the hypothesis
1. **Kinetic energy drops out.** Each field velocity φᵢ'(t) is zero, so the kinetic sum ½|φ'|² in the Friedmann constraint is zero. This leaves 3 Mpl² H(t)² = V(φ(t)).
2. **The Friedmann constraint rules out negative energy.** The left side is a square times a positive constant, so V(φ(t)) ≥ 0. This excludes a static anti de Sitter rest point in flat FRW.
3. **The hypothesis rules out positive energy.** φ(t) is a local minimum of V, so V(φ(t)) > 0 would give a metastable de Sitter vacuum, which the hypothesis forbids. Hence V(φ(t)) ≤ 0.
4. **The vacuum energy is zero.** Steps 2 and 3 together give V(φ(t)) = 0.
5. **The universe is not expanding.** Then 3 Mpl² H(t)² = 0. Since Mpl > 0, this gives H(t) = 0.
6. **The fields do not accelerate.** At an interior local minimum of a differentiable V the gradient is zero. Putting zero gradient and zero velocity into the Klein–Gordon equation φᵢ'' + 3Hφᵢ' + ∂ᵢV = 0 gives φᵢ''(t) = 0.

## Why the hypothesis is needed
Take the world with no fields, a constant potential V ≡ 3, Mpl = 1 and H ≡ 1. This world satisfies the Klein–Gordon equations (there are no fields, so they hold trivially) and the Friedmann constraint (3·1·1 = 0 + 3). The empty field configuration is trivially at rest and is a local minimum of the constant potential. Yet H = 1 ≠ 0. This is eternal de Sitter expansion driven by a stable positive vacuum, and the hypothesis is exactly what excludes it.

The Result is not a restatement of the hypothesis, for two reasons:
- It only constrains moments when the background trajectory actually rests at a minimum.
- It needs the Friedmann constraint to exclude the negative-energy case, which the hypothesis leaves open. Only the two together force the vacuum energy to be exactly zero.

```lean
/-- If at time `t` the background fields are at rest at a local minimum of the potential,
then the universe is momentarily non-expanding, the vacuum energy there vanishes, and the
fields have zero acceleration. -/
def Result (w : World) : Prop :=
  ∀ t : ℝ, IsLocalMin w.V (w.φ t) → (∀ i, deriv (fun s => w.φ s i) t = 0) →
    w.H t = 0 ∧ w.V (w.φ t) = 0 ∧ ∀ i, deriv (deriv (fun s => w.φ s i)) t = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The numbered claims (H(t)=0, V(φ(t))=0, φᵢ''(t)=0 at any instant when the fields are at rest at a local minimum) match `Result` exactly. The headline and summary say more than that:
  - "gives a non-expanding universe" and "cannot drive expansion of any kind" suggest an ongoing state. `Result` only gives H=0 at the single instant t. It says nothing about later times, or about whether the trajectory stays at the minimum.
  - "Stable vacuum" is used in place of the plain local minimum (`IsLocalMin`) that the Lean code uses.
  - In the n=0 case, a constant potential on a one-point space counts as a "local minimum" with no physical content. The English presents it as a physical vacuum.
  
  Because of these overstatements, and the rule that uncertainty means NO, I answer NO.
- **FROM_WILD.** The hypothesis is used once, by plugging in p := φ(t), to rule out V>0. Everything else comes from the modelling assumptions:
  - The Friedmann constraint with zero velocity gives 3Mpl²H² = V ≥ 0. This is what excludes the AdS case.
  - A local minimum of a C² potential on ℝⁿ has zero gradient (first-order condition). Putting that into the Klein–Gordon equation gives φ''=0.
  
  So `Result` is the hypothesis applied to one point, plus "a field at rest in flat FRW has H² ∝ V". That is a special case or restatement of "no dS minimum", not a consequence of the conjecture's quantum-gravity content. The "why needed" counterexample (V≡3, n=0) just restates `notAlways`.
- **NOVELTY.** That (meta)stable dS points are excluded, so Λ>0 cannot sit at rest and dark energy must roll (quintessence), is the central stated consequence of Obied–Ooguri–Spodyneiko–Vafa and the follow-up work. Ruling out a static AdS point in flat FRW is textbook (H² ≥ 0). The search found no paper stating the exact "instantaneous Minkowski" wording, but that wording adds nothing beyond trivial FRW algebra.
- **Verdict:** not worth keeping.

Searches: one standard web search on the de Sitter swampland conjecture and its cosmological consequences.
Sources:
- [Phenomenological Consequences of the Refined Swampland Conjecture (1810.06532)](https://arxiv.org/pdf/1810.06532)
- [Dark Energy and the Refined de Sitter Conjecture (1811.00554)](https://arxiv.org/pdf/1811.00554)
- [Further refining the de Sitter swampland conjecture (1811.08889)](https://arxiv.org/pdf/1811.08889)
- [Dark energy beyond quintessence: Constraints from the swampland (1902.11014)](https://arxiv.org/pdf/1902.11014)
- [Cosmological tests of quintessence in quantum gravity (2410.21243)](https://arxiv.org/pdf/2410.21243)
- [Dynamical de Sitter conjecture and quintessence model (2501.02258)](https://arxiv.org/html/2501.02258v3)
- [The string theory swampland in the Euclid, SKA and Vera Rubin observatory era](https://ar5iv.labs.arxiv.org/html/2101.02942)
