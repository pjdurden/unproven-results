# Under MOND, the flat rotation speed fixes the baryonic mass within a set numerical window, and V⁴/M varies by at most 10% between galaxies

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [078-under-mond-the-flat-rotation-speed-fixes-the-baryonic-mass-w-try3.lean](078-under-mond-the-flat-rotation-speed-fixes-the-baryonic-mass-w-try3.lean)

## Result
Take any galaxy i whose baryonic mass tends to M and whose rotation speed tends to V at large radius. Then

  1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M  (SI units).

Take any two galaxies i and j, with limits (M, V) and (N, U). Then

  10 · V⁴ · N ≤ 11 · U⁴ · M.

When the masses are positive, this says (V⁴/M) / (U⁴/N) ≤ 11/10. So across the whole population, the ratio of flat speed to the fourth power over baryonic mass varies by at most 10%. This bound does not depend on G or a₀. Measured rotation speed and visible mass therefore give an absolute, falsifiable test: one galaxy pair whose V⁴/M ratio differs by more than 10% rules the hypothesis out.

## How it follows from the hypothesis
1. **The total mass stays positive and bounded.** `flat` gives a positive limit for the baryonic mass, and limits are unique, so M > 0. Eventually Mb > M/2. Write T = Mb + Md for the total enclosed mass. The dark-mass cap gives Mb ≤ T ≤ (11/10)·Mb.
2. **Far out, the Newtonian acceleration goes to 0 from above.** Let x(r) = G·T(r)/r². It is eventually positive. It is squeezed between 0 and G·(11/10)·Mb(r)/r², which tends to 0. So x → 0 within (0, ∞).
3. **The deep-MOND limit applies along the rotation curve.** Composing with the deep-MOND clause gives q(r) = law(x)/√(a₀x) → 1.
4. **Rewriting the orbit equation.** Fix r > 0. The orbit equation says law(x) = v²/r, and law(x) ≥ x > 0. Using these two facts, (v²/q)² = (r·√(a₀x))² = r²·a₀·x = a₀·G·T(r).
5. **The total mass has a definite limit.** v²/q → V², so a₀·G·T(r) → V⁴.
6. **A two-sided bound.** Take limits in a₀G·Mb ≤ a₀G·T ≤ a₀G·(11/10)·Mb. This gives a₀GM ≤ V⁴ ≤ (11/10)·a₀GM.
7. **Numbers and scatter.** Using a₀ ∈ [1.0e-10, 1.5e-10] gives the numerical window. Applying step 6 to galaxy i (upper bound) and galaxy j (lower bound), then multiplying through by N ≥ 0 and M ≥ 0, cancels a₀G and gives 10·V⁴·N ≤ 11·U⁴·M.

## Why the hypothesis is needed
In the Newtonian world `wNewt`, flat curves come from a dark halo that keeps growing. There every galaxy has M = 1 and V = √G, so V⁴ = G² ≈ 4.45e-22, which is below 1.0e-10·G ≈ 6.67e-21. The lower bound fails, so Result fails. The result depends on two clauses of the hypothesis. The deep-MOND limit ties V⁴ to a₀ times the total mass. The dark-matter cap ties that total to the visible mass within 10%.

```lean
/-- Newtonian acceleration sourced by all mass enclosed within `r` in galaxy `i`. -/
def xacc (w : World) (i : ℕ) (r : ℝ) : ℝ := w.G * (w.Mb i r + w.Md i r) / r ^ 2

/-- Absolute baryonic Tully-Fisher window, and at most 10% spread of V⁴/M between any
two galaxies, for asymptotic baryonic masses M, N and flat speeds V, U. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, ∀ M N V U : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds N) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds U) →
    (1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M ∧
    10 * V ^ 4 * N ≤ 11 * U ^ 4 * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text states what Result says. The absolute window 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M is just a₀ ∈ [1.0, 1.5]e-10 times the 11/10 dark-matter factor. The pairwise bound 10·V⁴·N ≤ 11·U⁴·M is a ratio bound of 11/10. It is not overstated. One wording point: "V⁴/M varies by at most 10%" depends on the 10% dark-mass cap. MOND does not set that number.
- **FROM_WILD: NO.**
  1. Result is a special case of the hypothesis. The deep-MOND clause law(x) ~ √(a₀x), put into the modelling assumption v²/r = law(GM/r²) at large r, gives V⁴ = G·M·a₀ directly. That is the baryonic Tully-Fisher relation (BTFR), the textbook consequence Milgrom built MOND to produce. The hypothesis entry itself lists "rotation fixed by visible matter alone" as "[derived in literature]". The Lean proof only makes the standard limit argument rigorous.
  2. The "10% scatter" comes from a number the formalizer chose. Without the cap Md ≤ Mb/10 there is no 10%. With Md = 0 the scatter would be 0%, which is Milgrom's standard prediction of zero intrinsic scatter. So the headline falsifiability figure is decorative. It echoes a modelling choice and is not a prediction of the wild idea.
  3. The numerical window is just a₀'s assumed range. It also ignores the known disk-geometry factor of about 0.8 in the BTFR normalization (V⁴ = χ·a₀·G·M), so the "absolute test" is weaker than claimed. Real flat disks are not the point masses this model treats them as.
  4. The `wNewt` counterexample only shows that a growing halo can break the relation. It does not show anything new comes from MOND.
- **NOVELTY: KNOWN.** V⁴ = G·M·a₀ with no intrinsic scatter is Milgrom's 1983 prediction and is standard in the MOND reviews (Famaey & McGaugh 2012) and BTFR tests (McGaugh 2011; Papastergis et al. 2016). Measured scatter is about 0.034 dex in SPARC.
- **Search:** "MOND baryonic Tully-Fisher relation V^4 = G M a0 derivation deep-MOND limit zero intrinsic scatter".
- **Verdict:** not worth keeping. It is a formalized restatement of a known consequence, plus a tolerance chosen by the formalizer.

Sources:
- [Famaey & McGaugh, MOND review (arXiv:1112.3960)](https://arxiv.org/pdf/1112.3960)
- [MOND: Observational Successes and Failures (arXiv:2505.21638)](https://arxiv.org/pdf/2505.21638)
- [McGaugh, BTFR of gas-rich galaxies as a test of ΛCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [Papastergis et al., ALFALFA BTFR (arXiv:1602.09087)](https://arxiv.org/pdf/1602.09087)
- [A&A aa28410-16](https://www.aanda.org/articles/aa/pdf/2016/09/aa28410-16.pdf)
- [arXiv:1607.05103](https://arxiv.org/pdf/1607.05103v1)
- [arXiv:1711.09112](https://arxiv.org/pdf/1711.09112)
