# Under MOND with at most 10% dark matter, every flat rotation speed satisfies 1.0e-10 G M_b ≤ V⁴ ≤ 1.65e-10 G M_b

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [078-under-mond-with-at-most-10-dark-matter-every-flat-rotation-s-try1.lean](078-under-mond-with-at-most-10-dark-matter-every-flat-rotation-s-try1.lean)

## Result
Take any galaxy whose enclosed baryonic mass tends to a total M > 0 and whose rotation speed tends to a value V. Its asymptotic speed is then set by its baryonic mass, within a fixed window:

1.0e-10 m/s² · G M ≤ V⁴ ≤ 1.65e-10 m/s² · G M.

This is a baryonic Tully-Fisher law, V⁴ ∝ M, with a normalization bounded on both sides. The outer speed depends on no halo parameter, no radius and no other property of the galaxy. Only its visible mass enters. The 1.65 is 1.5 × 1.1: the largest allowed a₀ times the largest allowed dark-matter fraction.

## How it follows from the hypothesis
1. Fix a galaxy with Mb → M > 0 and v → V. For large enough r we have r > 0 and Mb(r) > M/2.
2. The Newtonian field x(r) = G(Mb+Md)/r² tends to 0 from above. It is positive because Mb > M/2 > 0. It is at most G·(11/10)Mb/r², because Md ≤ Mb/10, and that bound tends to 0. A squeeze argument finishes the step.
3. The deep-MOND limit is composed with step 2. This gives q(r) = law(x(r))/√(a₀x(r)) → 1.
4. Algebra at each large r: law(x) ≥ x > 0, so v ≠ 0. The orbit law gives law(x) = v²/r, and √(a₀x)² = a₀G(Mb+Md)/r². Together these give the exact identity v⁴/q² = a₀ G (Mb+Md).
5. The left side tends to V⁴/1² = V⁴.
6. The dark-matter bound 0 ≤ Md ≤ Mb/10 gives a₀G·Mb ≤ v⁴/q² ≤ a₀G·(11/10)·Mb for large r. Both bounds converge because Mb → M. Passing to the limit gives a₀GM ≤ V⁴ ≤ (11/10)a₀GM.
7. Combining this with 1.0e-10 ≤ a₀ ≤ 1.5e-10 gives the stated window.

## Why the hypothesis is needed
In the Newtonian world `wNewt`, a growing dark halo produces a flat curve. There the baryonic mass is M = 1 and the speed is V = √G, so V⁴ = G². That is about 6.7e-11 · G M, which is below 1.0e-10 · G M, so the Result fails. Without a deep-MOND law, the flat speed comes from the halo, and nothing ties V⁴ to the baryonic mass.

```lean
/-- Baryonic Tully-Fisher window: whenever a galaxy's baryonic mass converges to `M > 0`
and its rotation speed converges to `V`, the asymptotic speed obeys
`1.0e-10 · G M ≤ V⁴ ≤ 1.65e-10 · G M` (SI units). -/
def Result (w : World) : Prop :=
  ∀ (i : ℕ) (M V : ℝ), 0 < M →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`. For every galaxy, if Mb → M > 0 and v → V, then 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M. The 1.65 comes from 1.5 × 1.1, the largest allowed a₀ times the largest allowed dark-matter factor. Phrases like "depends on no halo parameter" are commentary, not part of the claim. One small overstatement: dark matter can still move V⁴ by up to 10% inside the window, so the speed is not set by the visible mass alone.
- **From the wild part.** The result really does depend on the MOND-specific parts of the hypothesis. The proof needs the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺, the dark-matter bound Md ≤ Mb/10, and the a₀ window. It does not follow from the modelling assumptions `orbit` and `flat`. The Newtonian world `wNewt` meets all of those and still breaks the Result, since there V⁴ ≈ 6.7e-11·G·M. Two of the hypothesis's clauses are never used: the Newtonian limit at high acceleration and law(x) ≥ x. A hostile caveat: the deep-MOND limit was built to reproduce Tully-Fisher, so this is a one-step corollary that sits close to a restatement. I still count it as resting on the wild part.
- **Weak counterexample.** The counterexample only works because of the units chosen. In `wNewt`, V⁴ = G² lands below the window only because G ≈ 6.7e-11. A different halo normalization would put a Newtonian world inside the window. So the counterexample shows the hypothesis is sufficient for the Result, but it shows only weakly that the hypothesis is needed.
- **Novelty.** This is the baryonic Tully-Fisher relation, V⁴ = a₀GM. Milgrom 1983 predicted it, and it is the best-known textbook consequence of MOND. The Lean version adds only a ±10% dark-matter allowance and a range for a₀.
- **Verdict.** Not worth keeping as a new result. It is a correct formalization of a known consequence, and could only serve as a sanity check.
- Search run: "MOND prediction baryonic Tully-Fisher relation V^4 = G M a0 Milgrom 1983". Sources:
  - [McGaugh 2011, BTFR of gas-rich galaxies as a test of ΛCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934), which gives the derivation a₀GM = V⁴
  - [Milgrom, "MOND – a review" (arXiv:1405.1695)](https://arxiv.org/pdf/1405.1695.pdf)
  - [ar5iv 1405.1695](https://ar5iv.labs.arxiv.org/html/1405.1695)
  - [arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935), which fits a₀ ≈ 0.96e-10
  - [arXiv:1704.00780](https://arxiv.org/pdf/1704.00780)
