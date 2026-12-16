# Newton-inferred halo masses add in quadrature, not linearly, when baryonic masses add

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [078-newton-inferred-halo-masses-add-in-quadrature-not-linearly-w-try1.lean](078-newton-inferred-halo-masses-add-in-quadrature-not-linearly-w-try1.lean)

## Result

An astronomer who trusts Newton converts a rotation speed into an enclosed mass `v² r / G`. For a flat rotation curve this inferred mass grows linearly with radius, with slope `D` (inferred halo mass per unit radius).

Let galaxy `k` have total baryonic mass equal to the sum of the baryonic masses of a nonempty finite set `S` of galaxies. It could be the remnant of a merger that conserves baryons. Then:

1. **Quadrature law.** `D_k²` equals `Σ D_i²` up to a factor between 10/11 and 11/10. Inferred halo masses combine like independent errors, not like masses.
2. **Missing halo mass.** If the `N` progenitors have equal baryonic mass, then at all sufficiently large radii `N · Mdyn_k(r)² < (6/5) · (Σ Mdyn_i(r))²`. The remnant shows less than a fraction `√(1.2/N)` of the total mass inferred for its progenitors. That is under 78% for two galaxies and under 11% for one hundred, although no baryons were lost.

The statement contains neither `a₀` nor the modified law. It can be tested using rotation speeds and baryonic masses alone.

## How it follows from the hypothesis

1. (`x_tendsto`) Dark mass is at most 10% of baryonic mass and baryonic mass is finite. So the Newtonian acceleration `x(r) = G(Mb+Md)/r²` is squeezed to 0 at large radius, and every galaxy's outskirts enter the deep-MOND regime.
2. (`v4_bounds`) Put `q(r) = law(x)/√(a₀x)`, which tends to 1. The orbit equation gives the identity `v⁴ = q² a₀ G (Mb+Md)`, in which the radius cancels. Using `Mb ≤ Mb+Md ≤ 1.1 Mb` and taking limits gives `a₀GM ≤ V⁴ ≤ 1.1 a₀GM`.
3. (`newton_limit`, `alg_low`, `alg_up`) The inferred mass per unit radius tends to `D = V²/G`. Hence `(a₀/G) M ≤ D² ≤ 1.1 (a₀/G) M`, so the square of the inferred halo slope tracks baryonic mass.
4. (`quad`) Baryonic mass is additive, so `D²` is additive up to the 10% dark matter allowance. The common constant `a₀/G` drops out.
5. (`equalMerge`) For `N` equal progenitors, each `D_i ≥ √X` with `X = (a₀/G)M`, so `(Σ D_i)² ≥ N²X`. Meanwhile `D_k² ≤ 1.1 N X`. Therefore `N D_k² < 1.2 (Σ D_i)²`.
6. (`sumLim`, `scale`, `main`) The summed inferred mass per unit radius tends to `Σ D_i`, so this strict inequality between limits carries over to all sufficiently large finite radii. Multiplying by `r²` gives the statement about enclosed masses.

## Why the hypothesis is needed

In a Newtonian world with real dark halos, halo mass can simply add. The world `wLin` has `law = id`, baryonic masses `1, 2, 3, ...`, and halos proportional to baryonic mass, so every rotation curve is flat. There `D_i` equals the baryonic mass. Combining masses 1 and 2 into 3 gives `D_k² = 9`, while the quadrature law allows at most `1.1 · (1 + 4) = 5.5`. The result therefore fails, which is `needs`. The square-root response at low acceleration and the near absence of dark matter are what force the quadrature rule.

```lean
/-- The mass within radius `r` of galaxy `i` that a Newtonian astronomer infers
from the rotation speed: `v² r / G`. -/
def newtonMass (w : World) (i : ℕ) (r : ℝ) : ℝ := (w.v i r) ^ 2 * r / w.G

/-- Each galaxy has an inferred halo mass per unit radius `D i > 0`. Whenever the total
baryonic mass of galaxy `k` is the sum of those of the galaxies in `S`:
the `D`'s add in quadrature up to ten percent, and for equal progenitors the inferred
mass of `k` at large radius is below `√(6/5 / N)` times the summed inferred mass. -/
def Result (w : World) : Prop :=
  ∃ D : ℕ → ℝ,
    (∀ i, 0 < D i ∧
      Filter.Tendsto (fun r => newtonMass w i r / r) Filter.atTop (nhds (D i))) ∧
    ∀ m : ℕ → ℝ, (∀ i, Filter.Tendsto (w.Mb i) Filter.atTop (nhds (m i))) →
      ∀ (S : Finset ℕ) (k : ℕ), S.Nonempty → m k = ∑ i ∈ S, m i →
        (10 / 11 * ∑ i ∈ S, (D i) ^ 2 ≤ (D k) ^ 2 ∧
          (D k) ^ 2 ≤ 11 / 10 * ∑ i ∈ S, (D i) ^ 2) ∧
        ((∀ i ∈ S, ∀ j ∈ S, m i = m j) →
          ∀ᶠ r in Filter.atTop,
            (S.card : ℝ) * (newtonMass w k r) ^ 2
              < 6 / 5 * (∑ i ∈ S, newtonMass w i r) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**MATCH**
- The English follows the Lean. `D_i` is the limit of `(v² r/G)/r`, and the 10/11 to 11/10 band on `D_k²` against `Σ D_i²` is stated.
- The equal-mass clause `N·Mdyn_k² < (6/5)(Σ Mdyn_i)²` at large radius is the same in both. The numbers check: √0.6 ≈ 0.775 (under 78%) and √0.012 ≈ 0.1095 (under 11%).
- The title says "add in quadrature" without the 10% tolerance, but the text gives it.
- The merger is only an interpretation ("could be the remnant"). Lean has no merger dynamics, only a galaxy `k` whose baryonic mass equals a sum.
- "Inferred halo mass" is really total Newton-inferred mass. This is harmless, because finite baryonic mass adds nothing to the slope as r → ∞.

**FROM_WILD**
- The result does not follow from the modelling assumptions alone. Flat curves with `law = id` and halos proportional to baryons give linear addition, which violates the bound (9 against 5.5).
- Two wild clauses carry the result. The deep-MOND square-root limit gives V⁴ ∝ M, and the 10% dark matter cap ties total mass to baryonic mass.
- The other clauses are not used: the numerical window on a₀, `law x ≥ x`, and the Newtonian limit at high acceleration. The result therefore tests the deep-MOND scaling plus negligible dark matter, not the value of a₀.
- The derivation is shallow. It is V⁴ = G M a₀ with D = V²/G, so D² = (a₀/G)M. Since M is additive, D² is additive. The equal-mass clause is then just √N against N.

**NOVELTY**
- I ran four searches: phantom halo mass adding in quadrature in mergers; V⁴ = V₁⁴ + V₂⁴ for merger remnants; subadditivity of phantom mass in deep MOND; and the deep-MOND two-body force and groups. I worked from search summaries and did not read the papers in full.
- I did not find the exact "inferred halo masses add in quadrature" wording, nor the √(1.2/N) bound.
- I still mark it KNOWN because the physics is the standard MOND mass–asymptotic-speed relation (baryonic Tully-Fisher) in different variables:
  - M G a₀ = V∞⁴ is stated as a MOND prediction in https://arxiv.org/pdf/2002.10204. The quadrature law is one line of algebra from it.
  - Non-additivity from the m^(1/2) scaling of the deep-MOND field is also established. Search results attribute it to Milgrom's reviews (candidates: https://arxiv.org/pdf/0801.3133v2 and https://ned.ipac.caltech.edu/level5/Sept01/Milgrom2/Milgrom6.html). Nonlinearity is discussed in https://arxiv.org/pdf/2503.07106.
  - The deep-MOND two-body force, with its (m₁+m₂)^(3/2) − m₁^(3/2) − m₂^(3/2) form, appeared in the search on MOND in galaxy groups (related: https://arxiv.org/abs/1810.03089v2).
  - Equal-mass galaxy mergers in MOND were simulated in https://arxiv.org/pdf/0705.4633.

**Worth keeping?**
- It has little value as a discovery. It is correct and depends on the hypothesis, but it repackages a textbook MOND relation.
- The claimed test is weak. Any theory that reproduces the observed baryonic Tully-Fisher relation with slope near 4, including dark matter models tuned to do so, gives the same quadrature rule for galaxies on that relation. Confirming it would not single out MOND.
- The model treats each galaxy as isolated and leaves out the external field effect, which matters at the large radii where the result applies.
