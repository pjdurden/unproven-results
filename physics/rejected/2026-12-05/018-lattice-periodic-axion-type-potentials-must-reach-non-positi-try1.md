# Lattice-periodic (axion-type) potentials must reach non-positive vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [018-lattice-periodic-axion-type-potentials-must-reach-non-positi-try1.lean](018-lattice-periodic-axion-type-potentials-must-reach-non-positi-try1.lean)

## Result
Take the effective field theory of any quantum-gravity theory that satisfies the hypothesis. Suppose its scalar potential is invariant under the integer lattice of field space. This is the discrete shift symmetry of a pure axion landscape: V(φ + k) = V(φ) for every k ∈ ℤⁿ. Then some field value has vacuum energy V ≤ 0. So a periodic axion potential cannot stay strictly positive everywhere. Its lowest point must have zero or negative vacuum energy.

## How it follows from the hypothesis
1. The potential is C², so it is continuous.
2. The unit box [0,1]ⁿ in field space is compact and nonempty. So V attains a minimum on the box at some point p.
3. Every field value y equals fract(y) + ⌊y⌋, taken componentwise. Here fract(y) lies in the unit box and ⌊y⌋ is an integer lattice vector. By lattice periodicity, V(y) = V(fract(y)) ≥ V(p). So p is a global minimum of V on all of field space.
4. A global minimum is a local minimum.
5. The hypothesis rules out a local minimum with V(p) > 0. So V(p) ≤ 0, which gives the required point.

## Why the hypothesis is needed
Take the world with no scalar fields and a constant potential V = 3, a pure cosmological constant with H = 1. This potential is trivially lattice-periodic and is positive at every point. So the Result fails there. Its constant positive potential is exactly the metastable de Sitter vacuum that the hypothesis forbids.

```lean
/-- If the scalar potential is invariant under integer lattice shifts of field space
(an axion-type discrete shift symmetry), then some field value has non-positive
vacuum energy. -/
def Result (w : World) : Prop :=
  (∀ (x : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (x + fun i => (k i : ℝ)) = w.V x) →
    ∃ p : Fin w.n → ℝ, w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches Result: a lattice-periodic potential has some point where V ≤ 0. "Its lowest point must have zero or negative vacuum energy" goes slightly further than Result's "some point has V ≤ 0", because it assumes a lowest point exists. But a lowest point does exist here: a continuous periodic function reaches its minimum. The phrase "pure axion landscape" is loose physics wording, since the Lean model only assumes integer-lattice periodicity on a flat field space. That counts as framing, not an overclaim.
- **From the wild part.** The hypothesis is only applied to one special case. Everything except step 5 is standard mathematics: a continuous periodic function on ℝⁿ reaches a global minimum, and a global minimum is also a local minimum. Step 5 then plugs that point into "no local minimum has V > 0". So Result is the hypothesis applied to one particular local minimum, the global one, which periodicity guarantees exists. It adds no physics beyond the conjecture itself. The Lean model's dynamics (Klein–Gordon equations, the Friedmann constraint, the FRW background) are never used.
  - Physically the conclusion is weaker than the hypothesis. The hypothesis bans every positive local minimum; Result only says the deepest point of a periodic potential is not positive. For example, V = Λ⁴(1 − cos φ) + ε with ε > 0 breaks both, so the counterexample is the same de Sitter vacuum the hypothesis already forbids.
  - The "why the hypothesis is needed" example (a constant V = 3 with zero fields) is the same counterexample as `notAlways`. It shows the hypothesis is logically required, but not that the result says anything new.
  - Verdict: a special case or restatement, not worth keeping.
- **Novelty.** I searched for "de Sitter swampland conjecture periodic axion potential minimum must be non-positive vacuum energy". I found no general theorem with this exact statement. The surrounding literature already treats the point as obvious:
  - Papers note that the refined dS conjecture fits the axion potential *because* it vanishes at the minimum.
  - arXiv:1811.04664 argues that positive-energy axion minima violate the dS conjecture.
  - Emelin & Tatar (1811.07378) discuss how periodic axion potentials clash with the gradient criterion.

  So the exact wording isn't published, but it is an elementary corollary and adds nothing.

Sources:
- [arXiv:1811.04664 (electroweak axion vs swampland)](https://arxiv.org/pdf/1811.04664v1)
- [arXiv:1811.07378 (Emelin & Tatar, Axion Hilltops…)](https://arxiv.org/abs/1811.07378)
- [arXiv:1811.05463 (Racetrack potentials and dS swampland)](https://arxiv.org/pdf/1811.05463)
- [arXiv:1904.05357 (From Swampland to Phenomenology and Back)](https://arxiv.org/pdf/1904.05357)
