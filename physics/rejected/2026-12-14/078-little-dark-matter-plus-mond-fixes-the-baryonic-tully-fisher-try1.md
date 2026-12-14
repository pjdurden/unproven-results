# Little dark matter plus MOND fixes the baryonic Tully-Fisher normalization to [1.0e-10, 1.65e-10] m/s²

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [078-little-dark-matter-plus-mond-fixes-the-baryonic-tully-fisher-try1.lean](078-little-dark-matter-plus-mond-fixes-the-baryonic-tully-fisher-try1.lean)

## Result
Take any galaxy in the world. Let M be its limiting total baryonic mass and V its asymptotic flat rotation speed. Then

1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M (SI units).

So the visible mass sets the flat rotation speed through the quartic baryonic Tully-Fisher law V⁴ ∝ G M. The constant lies in a narrow numerical window that is the same for every galaxy. The result does not assume a halo profile, a mass distribution or a particular interpolating function.

## How it follows from the hypothesis
1. **Quartic orbit identity** (`orbit_quartic`). Take r > 0 and let X = G(M_b + M_d)/r² be the Newtonian acceleration. The orbit equation gives v² = r · law(X). Let q = law(X)/√(a₀X). Then v⁴ = q² · a₀ G (M_b + M_d).
2. **The outer disc is in the deep-MOND regime.** M_b(r) tends to M > 0, and the hypothesis gives M_d ≤ M_b/10. So for large r the enclosed mass is positive and at most 2(M+1). A squeeze against G·2(M+1)/r² → 0 then shows that X(r) tends to 0 from above.
3. Combining step 2 with the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺ gives q(r)² → 1.
4. **Sandwich.** For large r, M_b ≤ M_b + M_d ≤ (11/10) M_b. The lower bound holds because M_d ≥ 0, and the upper bound is the dark-matter limit in the hypothesis. With q² ≥ 0 and step 1, this gives q² a₀ G M_b ≤ v⁴ ≤ q² a₀ G (11/10) M_b.
5. Take the limit on each side. Since v⁴ → V⁴ and M_b → M, this gives a₀ G M ≤ V⁴ ≤ (11/10) a₀ G M.
6. Apply the window 1.0e-10 ≤ a₀ ≤ 1.5e-10. The lower bound becomes 1.0e-10 · G M, and the upper factor is (11/10) · 1.5e-10 = 1.65e-10.

## Why the hypothesis is needed
Take the Newtonian world `wNewt`. It has law = id, one unit of baryons, and a dark halo that grows linearly with r. Its rotation curve is still flat: v → √G and M_b → 1. But V⁴ = G² ≈ 4.45e-21, while the lower bound needs at least 1.0e-10 · G ≈ 6.67e-21, so the relation fails. Newtonian dynamics with dark matter does not tie V⁴ to the baryonic mass. The quartic law and its constant need two parts of the hypothesis together: the deep-MOND limit and the 10% bound on dark matter.

```lean
/-- Baryonic Tully-Fisher relation with a pinned normalization: for every galaxy, the
asymptotic flat speed `V` and limiting baryonic mass `M` satisfy
`1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M`. -/
def Result (w : World) : Prop :=
  ∀ (i : ℕ) (M V : ℝ), 0 < M →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim states what `Result` says. For any galaxy, take M > 0 as the limit of M_b and V as the limit of v. Then 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M. The extra remarks ("no halo profile assumed", "same window for every galaxy") are accurate commentary and do not strengthen the statement.
- **FROM_WILD (NO):** The result does fail in the Newtonian counterexample, so it is not pure mathematics. But it is a textbook special case of the hypothesis, not a new consequence.
  - The deep-MOND limit law(x) ~ √(a₀x), applied to a mass that converges at large radius, gives V⁴ = a₀GM in one step. The hypothesis entry already lists this outcome under "If true … [derived in literature]".
  - The numerical window comes straight from the hypothesis. The lower end is the a₀ window's lower end. The upper end is the window's upper end times 11/10, and the 11/10 is just the arbitrary "Md ≤ Mb/10" encoding of "little dark matter".
  - So the content is the deep-MOND postulate with r → ∞ inserted, plus a bound copied from the hypothesis. That is a restatement.
  - The asymptotic flatness the derivation relies on is also assumed in `World.flat`, not derived.
  - Given the instruction to answer NO when unsure, this gets NO.
- **NOVELTY (KNOWN):** V⁴ = G·M·a₀ is Milgrom's own 1983 prediction: the baryonic Tully–Fisher relation with zero intrinsic scatter and a normalization set by a₀. It is the standard derivation in MOND reviews.
- **Verdict:** Not worth keeping. It is a correct but well-known one-line corollary, with a window chosen to fit.
- **Searches:** "MOND deep limit implies baryonic Tully-Fisher V^4 = G M a0 Milgrom 1983". Relevant results:
  - [arXiv:1107.2934](https://arxiv.org/pdf/1107.2934) (McGaugh, BTFR as test of ΛCDM vs MOND: a₀GM = V_f⁴)
  - [ar5iv 0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935) (v⁴ = GMa₀ attributed to Milgrom 1983)
  - [The MOND paradigm, arXiv:0801.3133](https://arxiv.org/pdf/0801.3133)
  - [astro-ph/9801102](https://arxiv.org/pdf/astro-ph/9801102)
  - [arXiv:1405.1695](https://arxiv.org/pdf/1405.1695.pdf)
  - [ar5iv 2311.08039](https://ar5iv.labs.arxiv.org/html/2311.08039)
