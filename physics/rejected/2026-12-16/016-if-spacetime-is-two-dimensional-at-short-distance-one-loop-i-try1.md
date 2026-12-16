# If spacetime is two-dimensional at short distance, one-loop integrals with two or more propagators are finite and the one-propagator divergence is weaker than any power of the cutoff

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [016-if-spacetime-is-two-dimensional-at-short-distance-one-loop-i-try1.lean](016-if-spacetime-is-two-dimensional-at-short-distance-one-loop-i-try1.lean)

## Result

Take a scalar field of squared mass M > 0 on the spacetime. In Schwinger's proper-time form, the one-loop integral with N propagators at zero external momentum is, up to the constant 1/(N-1)!,

∫ σ^(N-1) e^(-Mσ) P(σ) dσ over σ > 0,

where P is the return probability. In ordinary four-dimensional spacetime the N = 2 integral, which renormalizes the quartic coupling, diverges logarithmically. The N = 1 integral ("tadpole"), which shifts the squared mass, diverges quadratically, like 1/ε for a proper-time cutoff ε (a length squared).

The result says that for every M > 0:

1. Every one-loop integral with N ≥ 2 propagators converges with no cutoff, including the coupling-constant integral.
2. The tadpole T(ε) is a genuine convergent integral for every cutoff ε > 0.
3. ε^δ T(ε) → 0 as ε → 0 for every δ > 0. The quadratic divergence is replaced by something weaker than any power of the inverse cutoff.

No particular form of P is assumed, and no rate for the approach to two dimensions.

## How it follows from the hypothesis

1. **Short distances (`near0`).** Fix δ > 0. Since d_S → 2, we have d_S(σ) < 2 + 2δ for small σ, which is the inequality σP' > -(1+δ)P. So σ^(1+δ) P(σ) has nonnegative derivative and is increasing near 0. It is therefore bounded there, giving P(σ) ≤ C σ^(-1-δ).
2. **Long distances (`far`).** Since d_S → 4 > 0, P is eventually decreasing, hence bounded at large σ.
3. **Global bound (`glob`).** P is continuous, so it is bounded on the compact range in between. Together, P(σ) ≤ K(σ^(-1-δ) + 1) for all σ > 0.
4. **Convergence (`gam`, `master`).** For any real s > 0, choose δ = s/2. Then σ^s e^(-Mσ) P(σ) is dominated by K(σ^(s/2-1) + σ^s) e^(-Mσ), a sum of two convergent Gamma integrals. Taking s = N-1 gives part 1.
5. **Cutoff comparison (`tad`).** For σ > ε we have ε^s ≤ σ^s. So T(ε) converges, and ε^s T(ε) ≤ I(s), where I(s) is the finite integral of step 4 and does not depend on ε.
6. **Removing the cutoff (`main`).** With s = δ/2, 0 ≤ ε^δ T(ε) ≤ ε^(δ/2) I(δ/2), which tends to 0.

## Why the hypothesis is needed

The world P(σ) = 1/σ² has the same classical long-distance limit but stays four-dimensional at all scales. There the two-propagator integrand is e^(-σ)/σ for M = 1, which is at least 1/(eσ) on (0,1], so the integral diverges logarithmically. This is the theorem `needs`. The short-distance bound in step 1 is the only place the hypothesis enters, and every later step for short distances rests on it.

```lean
/-- One-loop integrand with `k + 1` propagators at zero external momentum, in proper-time
form, for a scalar field of squared mass `M` (the constant `1/k!` is dropped). -/
def loopIntegrand (w : World) (M : ℝ) (k : ℕ) (σ : ℝ) : ℝ :=
  σ ^ k * Real.exp (-(M * σ)) * w.P σ

/-- The one-propagator loop (mass shift) with proper times below `ε` cut off. -/
def tadpole (w : World) (M ε : ℝ) : ℝ :=
  ∫ σ in Set.Ioi ε, Real.exp (-(M * σ)) * w.P σ

/-- For every squared mass `M > 0`: all one-loop integrals with two or more propagators
converge without a cutoff; the cut off one-propagator loop is a convergent integral; and
it grows more slowly than every power of the inverse cutoff. -/
def Result (w : World) : Prop :=
  ∀ M : ℝ, 0 < M →
    (∀ n : ℕ, MeasureTheory.IntegrableOn (loopIntegrand w M (n + 1)) (Set.Ioi 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun σ : ℝ => Real.exp (-(M * σ)) * w.P σ) (Set.Ioi ε)) ∧
    (∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun ε : ℝ => ε ^ δ * tadpole w M ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**Verdict:** This is a correct, honestly stated consequence of the hypothesis, but it is textbook two-dimensional power counting. I would not keep it as a new result. At most, keep it as a formalised lemma.

**MATCH**
- The three English items correspond one to one with the three Lean conjuncts. The index `n + 1` gives N = n + 2 ≥ 2 propagators. The dropped 1/(N-1)!, the condition M > 0 and the zero external momentum are all disclosed.
- The headline omits "zero external momentum" and "M > 0", but the Result section states both.
- "The one-propagator divergence is weaker than any power" presumes that the tadpole diverges. Lean proves only the upper bound ε^δ T(ε) → 0. A finite tadpole is also allowed, for example if P ~ 1/(σ log²σ) near 0. The body's wording, "something weaker than any power", is acceptable.
- The statements about ordinary four-dimensional spacetime are background, not part of Result.

**FROM_WILD**
- Result is not a consequence of the modelling assumptions. The world P = 1/σ² satisfies every `World` field, but its N = 2 integral diverges logarithmically and its tadpole grows like 1/ε.
- The hypothesis is used for general P through the bound P ≤ C σ^(-1-δ), not through a chosen example. Result is also not equivalent to the hypothesis.
- The dependence is uneven across the three parts:
  - Part 1 needs only a short-distance dimension bounded below 4. A limit of 3 would also work, so it does not test "two".
  - Part 2 does not use the hypothesis. It follows from continuity, the long-distance assumption and the mass factor.
  - Part 3 is the only part that uses the value 2, and only as an upper bound. A limit below 2 would also work.
- The step from hypothesis to result is short: integrate the logarithmic slope, then compare with Gamma integrals.

**NOVELTY**
- The closest prior work is Calcagni, "Quantum field theory, gravity and cosmology in a fractal universe". It gives the superficial degree of divergence as δ = L(Dα − 2) − 2(I − L), with "at most logarithmic divergences" in the critical case α = 2/D.
- Setting L = 1 and α = 2/D gives δ = −2(I − 1). That is convergent for I ≥ 2 and logarithmic for I = 1, which is the claimed pattern. This substitution is mine; I did not find it written out in the part of the paper I checked.
- That paper's power counting uses the scaling of the spacetime measure, not a general return probability.
- Calcagni and co-authors (arXiv:1408.0199) already connect the return probability, the Schwinger representation and one-loop vacuum diagrams.
- Carlip's review (arXiv:1705.05417) says the infinities of QFT depend on dimension. It notes that Crane–Smolin and Haba were motivated by taming them, and it ties the propagator to the heat kernel by a Laplace transform.
- In ordinary two-dimensional scalar theory, it is standard that only the tadpole diverges, and only logarithmically. This is from background knowledge, not from a search.
- I did not find the exact formulation: d_S → 2 with no assumed rate, and ε^δ T(ε) → 0 for every δ > 0. That is a routine technical refinement, not new physics.

**Searches**
- Topics covered:
  - spectral dimension 2 with one-loop proper-time integrals
  - running spectral dimension with φ⁴ tadpole and coupling
  - Carlip with propagators and divergences
  - Crane–Smolin "universal regulator"
  - spectral dimension with power counting (Calcagni)
  - dimensional flow with finite loop corrections
- Limits: I read the papers through a page-summarising tool, and the final part of each of the three was not covered. I did not locate the original Crane–Smolin paper.

**URLs**
- https://ar5iv.labs.arxiv.org/html/1001.0571
- https://ar5iv.labs.arxiv.org/html/1408.0199
- https://ar5iv.labs.arxiv.org/html/1705.05417
- https://arxiv.org/pdf/0912.3142 (Calcagni, "Fractal universe and quantum gravity"; search result only)
