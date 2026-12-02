# Potentials that are fully periodic in every field have a global minimum with nonpositive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [018-potentials-that-are-fully-periodic-in-every-field-have-a-glo-try3.lean](018-potentials-that-are-fully-periodic-in-every-field-have-a-glo-try3.lean)

## Result
Suppose every scalar field is an axion, meaning the potential is periodic in each field: V(x + k) = V(x) for every integer vector k. Then V has a global minimum p, and V(p) ≤ 0. This rules out a purely axionic landscape whose energy is positive everywhere. For example, an axion potential sitting on a positive constant, such as V = Λ⁴(2 − cos θ), is excluded. A cosine-type potential is only allowed if its lowest vacuum has zero or negative energy.

## How it follows from the hypothesis
1. **A minimizer exists on the unit cell.** The cube K = [0,1]ⁿ is compact and nonempty, and V is continuous because it is C². So V attains a minimum over K at some point p (`IsCompact.exists_isMinOn`).
2. **That minimizer is global.** Take any x. Split each coordinate into its fractional part plus its floor: x = y + ⌊x⌋, where yᵢ = fract(xᵢ) lies in [0,1). Periodicity under the integer vector ⌊x⌋ gives V(x) = V(y). Since y is in K, V(p) ≤ V(y) = V(x) (`periodic_global_min`).
3. **A global minimum is a local minimum.** The inequality V(p) ≤ V(y) holds for every y, so it holds eventually in every neighbourhood of p.
4. **The hypothesis forces V(p) ≤ 0.** If V(p) were positive, p would be a metastable de Sitter vacuum, which the hypothesis forbids.

## Why the hypothesis is needed
Take the world with no fields (n = 0), constant potential V = 3, Mpl = 1 and H = 1. Friedmann holds because 3·1·1 = 0 + 3. The periodicity condition holds trivially. The only point of field space has V = 3 > 0, so no global minimum with V ≤ 0 exists. Steps 1 to 3 never use the hypothesis: periodicity and compactness only give a global minimum. The sign of its energy comes from the conjecture alone.

```lean
/-- If the potential is periodic under every integer shift of the fields (an all-axion
landscape), then it has a global minimum whose vacuum energy is nonpositive. -/
def Result (w : World) : Prop :=
  (∀ (x : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (x + fun i => (k i : ℝ)) = w.V x) →
    ∃ p : Fin w.n → ℝ, (∀ x, w.V p ≤ w.V x) ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the same thing as `Result`. If V is invariant under every integer shift, it has a global minimum p with V(p) ≤ 0. The example V = Λ⁴(2 − cos θ) needs a little care. Read literally with period 2π, it is not periodic under integer shifts. But you can rescale θ so the period is 1, and then the example is fine as an illustration. The English adds nothing that `Result` does not say.
- **FROM_WILD: NO.** The hypothesis is only used in a trivial, special-case way. Steps 1–3 are standard math: a continuous function on a compact set attains its minimum, periodicity makes that minimum global, and a global minimum is a local minimum. The hypothesis then rules out exactly "local minimum with V > 0", and Step 4 applies it to the point p from Step 3. So `Result` is just the hypothesis restricted to a class of potentials that is guaranteed to have a local minimum. Nothing about rolling, the gradient bound, the FRW trajectory, KG or Friedmann is used. The counterexample in "Why the hypothesis is needed" only shows the hypothesis is not a tautology. It does not show the conclusion depends on anything deep. Physically, "a pure axion potential cannot have a positive-energy minimum" is a direct reading of the conjecture, and the literature already says this.
- **NOVELTY: KNOWN.** The dS conjecture's conflict with cosine axion potentials, and with positive-energy axion minima and maxima, is a standard topic. See Emelin and Tatar, "Axion Hilltops, Kahler Modulus Quintessence and the Swampland Criteria" (https://arxiv.org/abs/1811.07378), and the racetrack/dS swampland analysis (https://arxiv.org/pdf/1811.05463). The search did not find this exact periodic-to-nonpositive-minimum statement written down. I count it as known anyway, because it is an immediate corollary of the conjecture in OOSV 2018 (https://arxiv.org/abs/1806.08362).
- **Verdict:** not worth keeping. It is a restated special case.

Search: "swampland de Sitter conjecture axion periodic potential minimum must be non-positive cosine potential".

Sources:
- [arXiv 1811.07378 – Axion Hilltops, Kahler Modulus Quintessence and the Swampland Criteria](https://arxiv.org/abs/1811.07378)
- [JHEP12(2018)032](https://link.springer.com/content/pdf/10.1007/JHEP12(2018)032.pdf)
- [arXiv 1811.05463 – Racetrack Potentials and the de Sitter Swampland Conjectures](https://arxiv.org/pdf/1811.05463)
- [arXiv 2310.05901](https://pdf.arxiv.org/pdf/2310.05901)
