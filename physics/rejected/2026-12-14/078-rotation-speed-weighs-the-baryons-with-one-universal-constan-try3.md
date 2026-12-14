# Rotation speed weighs the baryons with one universal constant (zero-scatter baryonic Tully-Fisher law to within 10%)

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [078-rotation-speed-weighs-the-baryons-with-one-universal-constan-try3.lean](078-rotation-speed-weighs-the-baryons-with-one-universal-constan-try3.lean)

## Result

Every World satisfying the hypothesis has a single constant κ, the same for every galaxy, with 1.0e-10·G ≤ κ ≤ 1.5e-10·G. For every galaxy, let M be the limit of its enclosed baryonic mass and V the limit of its rotation speed. Then:

κ · M ≤ V⁴ ≤ 1.1 · κ · M.

What this means:

- **Rotation speed measures baryonic mass.** The outer rotation speed of any galaxy gives its total visible mass to within 10%. The conversion factor is the same for every galaxy, whatever its size, surface density or rotation-curve shape.
- **Slope and scatter are fixed.** In log M against log V the relation has slope exactly 4. Its intrinsic scatter is at most log₁₀(1.1) ≈ 0.04 dex, and that bound comes only from the dark-matter allowance. For any two galaxies, V_i⁴ M_j ≤ 1.1 · V_j⁴ M_i.
- **Numeric window.** V⁴/(G M) must lie in [1.0e-10, 1.65e-10] m/s². A galaxy rotating much slower than (1.0e-10 · G M)^{1/4} is ruled out, and so is one rotating much faster than (1.65e-10 · G M)^{1/4}.

## How it follows from the hypothesis

These steps follow lemma `tf_bounds`. Fix a galaxy and write T(r) = M_b(r) + M_d(r).

1. **Pin the limits.** By `flat` and uniqueness of limits, M > 0 and V > 0.
2. **Bound the enclosed mass.** For large r, M/2 < M_b(r) < M + 1. The 10% dark-matter clause then gives M_b(r) ≤ T(r) ≤ 1.1 M_b(r). So T is eventually positive and bounded.
3. **The acceleration goes to zero.** Let x(r) = G T(r)/r². It is squeezed between 0 and G·1.1(M+1)/r², so x(r) → 0. It is also eventually positive, so x(r) → 0⁺.
4. **Apply the deep-MOND limit.** Compose it with step 3: law(x(r)) / √(a₀ x(r)) → 1.
5. **Use the orbit equation.** law(x(r)) = v²/r and √(a₀ G T/r²) = √(a₀ G T)/r. So the ratio in step 4 equals v(r)²/√(a₀ G T(r)), and this tends to 1.
6. **Solve for the mass term.** v² → V² and the ratio → 1 ≠ 0, so √(a₀ G T(r)) = v²/(ratio) → V². Squaring gives a₀ G T(r) → V⁴.
7. **Take limits of the bounds.** a₀ G M_b(r) ≤ a₀ G T(r) ≤ 1.1 · a₀ G M_b(r), and M_b → M. So a₀ G M ≤ V⁴ ≤ 1.1 · a₀ G M.
8. **Set the constant.** Take κ = a₀ G. It does not depend on the galaxy, and the window a₀ ∈ [1.0e-10, 1.5e-10] puts κ in [1.0e-10 G, 1.5e-10 G].

## Why the hypothesis is needed

The Newtonian world `wNewt` is a valid World. It has law = id and a halo that grows linearly, with G = 6.674e-11, M = 1 and V⁴ = G². Result would need κ ≤ V⁴/M = G², but also κ ≥ 1.0e-10 G. That would require G ≥ 1.0e-10, which is false.

More generally, in a Newtonian world V is set by the halo, which is unconstrained, so V⁴/M can take any value from galaxy to galaxy. Three parts of the hypothesis are doing the work:

- the deep-MOND limit, which ties V⁴ to the total mass through a₀;
- the 10% dark-matter bound, which ties the total mass to the baryons;
- the a₀ window, which fixes the numbers.

The Newton-limit and boost clauses are not used.

This is the baryonic Tully-Fisher relation. Its zero-scatter, slope-4 form is Milgrom's known MOND prediction. What is added here is a machine-checked derivation in which the scatter bound comes only from the dark-matter allowance and holds for every galaxy with one shared constant.

```lean
/-- One universal constant `κ` (with `κ / G` in the MOND window) converts the asymptotic
baryonic mass `M` of every galaxy into its asymptotic flat speed `V`, to within 10%:
`κ M ≤ V⁴ ≤ 1.1 κ M`. -/
def Result (w : World) : Prop :=
  ∃ κ : ℝ, (1.0e-10 : ℝ) * w.G ≤ κ ∧ κ ≤ (1.5e-10 : ℝ) * w.G ∧
    ∀ (i : ℕ) (M V : ℝ),
      Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
      Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
      κ * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (κ * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** Every English claim follows from Result.
  - The window V⁴/(GM) ∈ [1.0e-10, 1.65e-10] comes from κ ∈ [1.0e-10·G, 1.5e-10·G] times the 1.1 factor.
  - The pairwise bound V_i⁴M_j ≤ 1.1·V_j⁴M_i comes from chaining κM_i ≤ V_i⁴ and V_j⁴ ≤ 1.1κM_j.
  - "Slope 4" and "≤ log₁₀1.1 dex scatter" are restatements of the two-sided bound. Nothing in the English goes beyond the Lean statement.
  - The `wNewt` argument (κ ≤ G² against κ ≥ 1e-10·G) is correct.
  - One mild overreach: "whatever its … rotation-curve shape" is only true inside this model, which uses spherical enclosed mass. Real thin disks add a geometry factor χ ≈ 0.8 (astro-ph/0403610). That is a limit of the model, not a mismatch with Result.
- **From the wild part.** The proof really does use the deep-MOND limit law(x) ~ √(a₀x) and the ≤10% dark-mass clause. The `wNewt` countermodel shows Result fails without them, so the hypothesis is doing work.
  - But this is the textbook consequence that MOND was built to produce. In deep MOND with a bounded enclosed mass, v⁴ → G·M·a₀.
  - The only new ingredient is the 10% scatter bound, and it simply passes through the arbitrary 10% threshold in the Lean hypothesis. Change the clause to 20% and you get 20%. That is bookkeeping, not physics.
  - I marked YES because it is not a restatement. A hostile referee would still call it close to decorative.
- **Novelty.** Known since Milgrom 1983. MOND's baryonic Tully-Fisher relation V⁴ = a₀GM has slope 4, zero intrinsic scatter and a normalisation set by a₀. It has been tested many times: McGaugh 2011 found a₀ = 1.24±0.14e-10 m/s², and SPARC gives an intrinsic scatter of about 0.034 dex.
- **Verdict: not worth keeping as a result.** It is a correct formalisation of a well-known prediction. The only extra (the 10% bound) is an artifact of a chosen parameter, and the model leaves out the disk geometry that matters for real comparisons. At most it belongs in a library as a sanity-check lemma.
- **Search:** "MOND prediction baryonic Tully-Fisher V^4 = G M a0 zero intrinsic scatter Milgrom 1983"

Sources:
- [McGaugh 2011, BTFR of gas-rich galaxies as a test of ΛCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [PRL 106, 121303 (2011)](https://physics.aps.org/featured-article-pdf/10.1103/PhysRevLett.106.121303)
- [MOND: Observational Successes and Failures (arXiv:2505.21638)](https://arxiv.org/pdf/2505.21638)
- [Modified Newtonian Dynamics review (arXiv:2501.17006)](https://arxiv.org/pdf/2501.17006)
- [Mass Discrepancy-Acceleration Relation (astro-ph/0403610)](https://arxiv.org/pdf/astro-ph/0403610)
- [Gas-dominated ALFALFA BTFR (arXiv:1602.09087)](https://arxiv.org/pdf/1602.09087)
- [M/L effect on BTFR (arXiv:1711.09112)](https://arxiv.org/pdf/1711.09112)
