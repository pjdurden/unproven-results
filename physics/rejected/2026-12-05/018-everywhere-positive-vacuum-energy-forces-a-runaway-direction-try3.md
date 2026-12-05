# Everywhere-positive vacuum energy forces a runaway direction to infinite field distance

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [018-everywhere-positive-vacuum-energy-forces-a-runaway-direction-try3.lean](018-everywhere-positive-vacuum-energy-forces-a-runaway-direction-try3.lean)

## Result
Take a world whose scalar potential is strictly positive at every point of field space, so every field configuration carries positive vacuum energy. Pick any field value x₀ and any distance R. Then some field value y lies farther than R from the origin and has energy no higher than at x₀: V(y) ≤ V(x₀).

So a positive potential cannot confine the fields. From any starting point there are valleys reaching to arbitrarily large field distance along which the energy never rises above where you started. This means positive dark energy needs a runaway direction to infinite distance in moduli space, which is the setting where swampland distance-type arguments apply.

## How it follows from the hypothesis
1. Suppose the claim fails for some x₀ and R. Then every y with ‖y‖ > R has V(y) > V(x₀).
2. Choose a radius R' ≥ max(R, ‖x₀‖). The closed ball of radius R' in ℝⁿ is compact and contains x₀.
3. V is C², so it is continuous. A continuous function on a nonempty compact set attains its minimum, so V has a minimizer p on the ball, and V(p) ≤ V(x₀).
4. That minimizer is a global minimum on all of field space. Inside the ball this is step 3. Outside the ball, ‖y‖ > R' ≥ R, so step 1 gives V(y) > V(x₀) ≥ V(p).
5. A global minimum is a local minimum. Since V > 0 everywhere, V(p) > 0. So p is a metastable de Sitter vacuum, which the hypothesis forbids. This contradiction proves the result.

## Why the hypothesis is needed
Take a world with no scalar fields (n = 0), constant potential V = 3, H = 1 and Mpl = 1. This is the static de Sitter universe, and it satisfies Klein–Gordon and Friedmann. The potential is positive everywhere. But field space is a single point, so no field value has norm greater than 0, and the result fails with R = 0. This world has a positive-energy local minimum, so it violates the hypothesis. Without the no-de-Sitter assumption, positive energy can sit in a confining well with no runaway direction.

```lean
/-- If the vacuum energy is positive at every point of field space, then from any field
value `x₀` there are field values arbitrarily far away (beyond any radius `R`) whose
energy does not exceed that at `x₀`: a positive potential must have a runaway valley to
infinite field distance. -/
def Result (w : World) : Prop :=
  (∀ x, 0 < w.V x) →
  ∀ (x₀ : Fin w.n → ℝ) (R : ℝ), ∃ y : Fin w.n → ℝ, R < ‖y‖ ∧ w.V y ≤ w.V x₀
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** The English claims more than the Lean `Result` proves.
- `Result` only says this: for every x₀ and R, some single point y has ‖y‖ > R and V(y) ≤ V(x₀). It gives a sequence of separate points going out to infinity.
- The English claims "valleys reaching to arbitrarily large field distance along which the energy never rises above where you started" and "a runaway direction to infinite distance in moduli space." Those are claims about connected paths or directions with V ≤ V(x₀) along them. `Result` does not prove that. The points it gives need not lie on any curve, and the region where V ≤ V(x₀) could be split into separate pieces.
- The norm on `Fin n → ℝ` in Mathlib is the sup norm, not the Euclidean distance the English implies. This one doesn't matter much, since all norms on ℝⁿ are equivalent, but the English doesn't say which norm it means.
- The final step, "positive dark energy needs a runaway direction … where swampland distance-type arguments apply," is commentary that the formal statement doesn't support.

**2. FROM_WILD: NO.** Once V > 0 everywhere, the hypothesis just means "V has no local minimum." `Result` is the contrapositive of a textbook fact: a continuous function on ℝⁿ that stays above V(x₀) outside some ball reaches a global minimum (by the extreme value theorem on a compact ball). So the proof uses the hypothesis only as "no local minimum" plus basic real analysis.
- No physics enters. The Klein–Gordon equation, the Friedmann constraint, Mpl and the trajectory φ(t), H(t) are never used.
- Nothing specific to quantum gravity or de Sitter enters either.
- The step from "no dS minimum" to "the potential must run away" is the content of the conjecture itself, stated in different words.
- The "why the hypothesis is needed" example uses n = 0, so field space is a single point and no y can satisfy ‖y‖ > R. That shows the hypothesis is formally necessary, but it shows nothing about physics.

**3. NOVELTY: KNOWN.** That runaway or decaying potentials follow from having no dS vacuum is standard swampland lore. OOSV (1806.08362) describe it, as do Dine–Seiberg-type runaway arguments. The asymptotic dS conjecture literature makes it sharper by requiring exponential decay toward the boundary of field space. Search used: "de Sitter swampland conjecture positive potential must run away to infinite field distance". It returned the papers below. None of them states the exact "must run away" claim in these words, but the general picture is well established and the mathematical step is elementary.

Verdict: not worth keeping. The English overstates the result, and the result itself is the hypothesis plus the extreme value theorem.

Sources:
- [Hebecker–Wrase, The asymptotic dS Swampland Conjecture (1810.08182)](https://ar5iv.arxiv.org/html/1810.08182)
- [Calderón-Infante et al., JHEP06(2023)129](https://link.springer.com/article/10.1007/JHEP06(2023)129)
- [Freigang et al., JCAP 2023 080](https://www.iris.unict.it/retrieve/4d7bd61e-b46e-43e3-b5a6-76b91b014288/Freigang_2023_J._Cosmol._Astropart._Phys._2023_080.pdf)
- [Uplifts in the Penumbra (2412.12253)](https://arxiv.org/pdf/2412.12253)
- [arXiv:2211.09128](https://www.arxiv.org/pdf/2211.09128v2)
- [Hitchhiker's Guide to the Swampland (2509.02632)](https://arxiv.org/pdf/2509.02632)
- [JHEP08(2019)160](https://link.springer.com/article/10.1007/JHEP08(2019)160)
- [arXiv:2209.11821](https://web3.arxiv.org/pdf/2209.11821v2)
- [OOSV 2018](https://arxiv.org/abs/1806.08362)
