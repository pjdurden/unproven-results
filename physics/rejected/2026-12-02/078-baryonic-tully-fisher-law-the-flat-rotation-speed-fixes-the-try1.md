# Baryonic Tully-Fisher law: the flat rotation speed fixes the baryonic mass to within a factor of 1.65

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [078-baryonic-tully-fisher-law-the-flat-rotation-speed-fixes-the-try1.lean](078-baryonic-tully-fisher-law-the-flat-rotation-speed-fixes-the-try1.lean)

## Result

Take any galaxy in the world. Let M be its total baryonic mass and V its asymptotic flat rotation speed (both are limits as r → ∞). Then

  1.0e-10 m/s² · G M ≤ V⁴ ≤ 1.65e-10 m/s² · G M.

So V⁴/(G M) is the same in every galaxy up to a factor of 1.65, and its value is close to the MOND acceleration scale. The flat speed is fixed by visible mass alone and must grow as M^(1/4). The number 1.65 comes from two sources: the factor 1.5 width of the allowed window for a₀, and the factor 1.1 from the dark matter that is still allowed (at most 10% of the baryons). In a Newtonian world with dark halos, V is set by the halo, and nothing ties V⁴ to the baryonic mass.

## How it follows from the hypothesis

1. Take a galaxy i and limits Mb i r → M and v i r → V. The `flat` axiom gives a limit M' > 0. Limits are unique, so M = M' > 0. Then for all large r we have r > 0 and Mb i r > M/2 > 0.
2. The dark-matter bound Md ≤ Mb/10 gives Mb ≤ S(r) := Mb + Md ≤ (11/10) Mb for r > 0.
3. The Newtonian acceleration x(r) = G S(r)/r² lies between 0 and G (11/10) Mb/r². That upper bound tends to 0, so the squeeze theorem gives x(r) → 0. Since x(r) > 0 eventually, x(r) → 0⁺.
4. Combine this with the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺. Along the galaxy, q(r) := law(x(r))/√(a₀ x(r)) → 1.
5. The orbit equation gives v² = r · law(x). Also √(a₀ x) · r = √(a₀ G S). Since law(x) ≥ x > 0, q is never zero, and so √(a₀ G S(r)) = v(r)² · q(r)⁻¹ for large r. This tends to V².
6. Squaring gives a₀ G S(r) → V⁴.
7. Pass the bounds from step 2 to the limit: a₀ G M ≤ V⁴ ≤ (11/10) a₀ G M.
8. The window 1.0e-10 ≤ a₀ ≤ 1.5e-10 then gives 1.0e-10 · G M ≤ V⁴ ≤ 1.65e-10 · G M.

## Why the hypothesis is needed

In the Newtonian world `wNewt`, every galaxy has M = 1 kg and a flat curve with V = √G, carried by a dark halo that keeps growing. There V⁴ = G² ≈ 4.45e-21, which is below 1.0e-10 · G · M ≈ 6.67e-21. So the relation fails (`needs`). The proof uses each wild ingredient:
- the deep-MOND limit turns the orbit equation into V⁴ ∝ G M;
- the boost law(x) ≥ x keeps the ratio q away from zero;
- the near-absence of dark matter ties the enclosed mass to the baryons;
- the a₀ window sets the numerical constants.

```lean
/-- Baryonic Tully-Fisher relation: in every galaxy, the fourth power of the asymptotic
flat rotation speed is fixed by the total baryonic mass, `V⁴ / (G M) ∈ [1.0e-10, 1.65e-10]`. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** Result says that for every galaxy, with M the limit of the baryonic mass and V the limit of the rotation speed, V⁴ lies between 1.0e-10·G·M and 1.65e-10·G·M. The English says the same thing. The extra wording ("grows as M^(1/4)", "close to the MOND scale", where 1.65 comes from 1.5 × 1.1) is commentary and matches the bounds. The English is actually weaker than it could be. Each world has a single fixed a₀, so within one world the real spread between galaxies is only a factor of 1.1, not 1.65. That does not make the English wrong. The counterexample numbers check out: G² ≈ 4.45e-21 is less than 1.0e-10·G ≈ 6.67e-21.
- **From the wild part.** The proof depends on the deep-MOND limit law(x) ~ √(a₀x) and on the "almost no dark matter" bound, and both are used in an essential way. The modelling assumptions (orbit, flat) alone do not give the result: wNewt satisfies them and breaks it. The "boost" clause law(x) ≥ x does little; it only keeps the ratio away from zero. A hostile objection: the deep-MOND limit was built to produce flat curves with V⁴ = G·M·a₀. So the Result is close to restating the hypothesis applied to a point mass at large radius. The only real work is the limit argument and a 10% widening for dark matter. I count it as resting on the wild part, but just barely.
- **Novelty.** This is the baryonic Tully-Fisher relation, V⁴ = G·M·a₀. Milgrom predicted it in 1983 as a direct consequence of the MOND force law, and every MOND review derives it in a couple of lines. The hypothesis entry itself lists it under "If true … [derived in literature]". Nothing new here beyond a careful formalization with error bars on a₀ and the dark matter allowance.
- **Verdict:** keep it only as a sanity-check formalization of a textbook MOND consequence. It is not a new result.
- **Search used:** "MOND deep limit implies baryonic Tully-Fisher relation V^4 = G M a0 Milgrom 1983". Sources:
  - [arXiv 2501.17006 (MOND review)](https://arxiv.org/pdf/2501.17006)
  - [arXiv 1107.2934 (BTFR of gas-rich galaxies as a test of ΛCDM and MOND)](https://arxiv.org/pdf/1107.2934)
  - [arXiv 1912.00716 (Milgrom, reaction vs. prediction)](https://arxiv.org/pdf/1912.00716)
  - [arXiv 0810.4065 (scale-invariance definition of deep MOND, which yields BTFR)](https://www.arxiv.org/pdf/0810.4065)
  - [ar5iv 0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
  - [arXiv 2301.02829](https://arxiv.org/pdf/2301.02829)
