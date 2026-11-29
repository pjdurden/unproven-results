# Low-acceleration modified gravity leaves at most 10% galaxy-to-galaxy scatter in V⁴/M_b

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [078-low-acceleration-modified-gravity-leaves-at-most-10-galaxy-t-try2.lean](078-low-acceleration-modified-gravity-leaves-at-most-10-galaxy-t-try2.lean)

## Result
Take any two galaxies i and j. Suppose their baryonic masses tend to M_i, M_j > 0 and their rotation speeds level off at V_i and V_j. Then

V_i⁴ · M_j ≤ 1.1 · V_j⁴ · M_i.

So the ratio V⁴/M_b is the same for every galaxy in the world, to within a factor of 1.1. This is a scatter bound between galaxies. The previously rejected result was a band around one value; this one is different in three ways:
* The bound does not depend on G.
* It does not depend on the value of a₀, and it does not use the window [1.0, 1.5]e-10. The whole width comes from the 10% dark-matter allowance.
* Sharper by a factor of 1.5: the absolute band from the a₀ window only gives a ratio of 1.65 between two galaxies. The one shared a₀ cancels when two galaxies are compared, and that brings the ratio down to 1.1.

Two consequences follow directly. First, any galaxy with more than 10% more baryons than another rotates faster at large radius. Second, a test that needs neither G nor a₀ is enough to rule out the hypothesis: find two galaxies whose V⁴/M_b ratios differ by more than 10% (0.04 dex).

## How it follows from the hypothesis
1. **The Newtonian acceleration goes to zero.** Let x(r) = G(M_b + M_d)/r² in galaxy i. The bound M_d ≤ M_b/10 gives 0 ≤ x(r) ≤ G·(1.1 M_b(r))/r². The upper bound tends to 0 because M_b → M. By the squeeze theorem, x(r) → 0.
2. **It approaches zero from above.** Since M_b(r) → M > 0, eventually M_b(r) > 0, so x(r) > 0 for large r. Steps 1 and 2 together say x(r) → 0⁺.
3. **Apply the deep-MOND limit.** Composing the limit law(x)/√(a₀x) → 1 (x → 0⁺) with x(r) gives a ratio q(r) = law(x(r))/√(a₀x(r)) that tends to 1 as r → ∞.
4. **An exact identity from the orbit equation.** The orbit equation gives v² = r·law(x). Using √(a₀x)² = a₀x and a short field identity, (v²/q)² = a₀G(M_b + M_d) exactly at every large r.
5. **Take the limit.** Since v → V and q → 1, the left side of step 4 tends to V⁴. So a₀G(M_b(r) + M_d(r)) → V⁴.
6. **Bound V⁴ for one galaxy.** We have M_b ≤ M_b + M_d ≤ 1.1 M_b, and M_b → M. Comparing limits gives a₀GM ≤ V⁴ ≤ 1.1·a₀GM.
7. **Compare two galaxies.** One a₀ serves every galaxy. Combine the upper bound for galaxy i with the lower bound for galaxy j: V_i⁴M_j ≤ 1.1·a₀G·M_iM_j ≤ 1.1·V_j⁴M_i. Both G and a₀ drop out.

## Why the hypothesis is needed
The counterexample `wMulti` satisfies every World axiom. Its dynamics are Newtonian (law = id), and every galaxy has the same baryonic mass of 1 kg. Galaxy i has a dark halo M_d = (i+1)·r and the rotation curve v² = G/r + G(i+1), which is flat with V_i⁴ = G²(i+1)². Comparing galaxies 1 and 0 gives 4G² ≤ 1.1·G², which is false.

The argument uses two clauses of the hypothesis:
* **The deep-MOND limit.** It fixes the exponent 4 and gives a single acceleration constant shared by all galaxies.
* **The dark-matter cap.** It ties the dynamical mass to the baryons.

The high-acceleration (Newtonian) clauses are not used. The previously rejected result was the baryonic Tully-Fisher relation itself. This one is its universality: it has no free normalization and almost no intrinsic scatter. That property is also a known MOND prediction in the literature, but here it comes with an explicit bound (1.1) that holds independently of G and a₀.

```lean
/-- Universality of the flat-speed / baryonic-mass ratio: for any two galaxies with
limiting baryonic masses `Mi, Mj > 0` and flat speeds `Vi, Vj`,
`Vi⁴ / Mi ≤ 1.1 · Vj⁴ / Mj`, independently of `G` and of any acceleration constant. -/
def Result (w : World) : Prop :=
  ∀ (i j : ℕ) (Mi Vi Mj Vj : ℝ), 0 < Mi → 0 < Mj →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds Mi) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds Vi) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds Mj) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds Vj) →
    Vi ^ 4 * Mj ≤ (11 / 10) * (Vj ^ 4 * Mi)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says. For any two galaxies, `Vi⁴·Mj ≤ 1.1·Vj⁴·Mi`, and the statement has no G and no a₀ in it. The stated consequences follow from it:
  - A galaxy with more than 10% more baryons has the larger flat speed.
  - 0.04 dex is log₁₀(1.1).

  The "1.65 vs 1.1" comparison is only commentary and adds nothing to the claim.
- **From wild: no.** This is a restatement of a corollary.
  - **It is the rejected result, divided by itself.** Step 7 of the claimed proof uses the per-galaxy band a₀GM ≤ V⁴ ≤ 1.1·a₀GM, which is the baryonic Tully-Fisher relation already rejected as a result. It takes the upper bound for one galaxy and the lower bound for another, and the shared a₀G cancels. Removing a common constant by taking a ratio is not a new consequence of the hypothesis.
  - **The hypothesis states the result almost directly.** The deep-MOND clause `law x ~ √(a₀x)` as x → 0⁺, combined with flat curves and circular orbits, gives V⁴ = a₀·G·M_dyn at once. It is the textbook one-line derivation.
  - **The 1.1 is not physics.** It is the 10% dark-matter cap that the formalizer wrote into `Hypothesis`. It is not a scatter prediction of MOND. Change the cap to 5% and the "result" becomes 1.05.
  - **"No dependence on G or a₀" is only how the comparison is built.** Any relation with one universal normalization has this property when two galaxies are compared.
  - **The idealizations do the work.** Exact spherical enclosed-mass dynamics, no external field effect and exact asymptotic flatness make "zero intrinsic scatter" hold by construction. Real MOND has disk-geometry factors χ ≈ 0.8 that vary somewhat with how mass is distributed, plus the external field effect. So the "tiny scatter" in the Lean world does not translate into a sharp observational test.

  The deep-MOND clause and the dark-matter cap are used for real, so the hypothesis is not just decoration. But what you get is a special case or restatement of a known result, not a new consequence.
- **Novelty: known.** MOND's standard prediction is a baryonic Tully-Fisher relation with slope exactly 4, zero intrinsic scatter and one universal normalization 1/(a₀G). Milgrom predicted in 1983 that low-surface-brightness galaxies would follow the same relation with the same normalization. "V⁴/M_b is universal across galaxies" is that prediction. The ratio test proposed here (more than 0.04 dex variation in V⁴/M_b) is the standard intrinsic-scatter test. SPARC analyses already measure an intrinsic scatter of about 0.034 dex, below this bound.
- **Searches:** I ran one: "MOND prediction baryonic Tully-Fisher relation no intrinsic scatter V^4 = G M a0 universal normalization".
- **Verdict:** Do not keep it. It is the rejected baryonic Tully-Fisher result divided by itself, with an arbitrary constant taken from the formalization.

Sources:
- [MOND: Observational Successes and Failures (arXiv:2505.21638)](https://arxiv.org/pdf/2505.21638)
- [BTFR of Gas Rich Galaxies as a Test of ΛCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [MOND: Observational Phenomenology and Relativistic Extensions (arXiv:1112.3960)](https://arxiv.org/pdf/1112.3960)
- [Mining the SPARC database: hidden variables in the BTFR (arXiv:2101.01537)](https://arxiv.org/pdf/2101.01537)
- [BTFR with gas-dominated ALFALFA galaxies (arXiv:1602.09087)](https://arxiv.org/pdf/1602.09087)
- [A historical perspective on MOND (arXiv:1404.0531)](https://arxiv.org/pdf/1404.0531)
