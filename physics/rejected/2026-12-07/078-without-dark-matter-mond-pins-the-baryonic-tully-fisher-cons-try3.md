# Without dark matter, MOND pins the baryonic Tully-Fisher constant V⁴/(G M) to the window [1.0e-10, 1.65e-10] m/s²

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [078-without-dark-matter-mond-pins-the-baryonic-tully-fisher-cons-try3.lean](078-without-dark-matter-mond-pins-the-baryonic-tully-fisher-cons-try3.lean)

## Result

Take any galaxy whose enclosed baryonic mass tends to M and whose rotation speed tends to V at large radius. Then

  1.0e-10 · G·M ≤ V⁴ ≤ 1.65e-10 · G·M  (SI units).

So the flat rotation speed fixes the total visible mass to within the stated factor. Two things set the window. The a₀ range gives the lower edge and most of the upper edge. The 10% allowance for dark matter widens the upper edge by a factor of 11/10.

## How it follows from the hypothesis

1. From `flat`, the baryonic mass has a positive limit. By uniqueness of limits this limit is the given M, so M > 0. The constant a₀ is positive because a₀ ≥ 1.0e-10.
2. Write T(r) = Mb + Md for the total enclosed mass and x(r) = G·T(r)/r² for the Newtonian acceleration. The dark-matter clause gives Mb ≤ T ≤ (11/10)·Mb for every r > 0.
3. x(r) → 0⁺:
   - x is squeezed between 0 and G·(11/10)·Mb/r², and that upper bound tends to 0.
   - x is eventually positive, because Mb is eventually above 0 (it converges to M > 0).
4. By the deep-MOND clause, q(r) = (law(x)/√(a₀x))² → 1.
5. Algebra (`tf_key`): the orbit equation v²/r = law(x) gives v⁴ = q(r)·a₀·G·T(r) whenever r > 0 and x > 0.
6. Sandwich: by step 2, q·a₀·G·Mb ≤ v⁴ ≤ q·a₀·(11/10)·G·Mb holds eventually. Pass to the limit using v⁴ → V⁴, q → 1 and Mb → M. This gives a₀GM ≤ V⁴ ≤ (11/10)a₀GM.
7. Insert the window 1.0e-10 ≤ a₀ ≤ 1.5e-10.

## Why the hypothesis is needed

In the Newtonian world `wNewt` (law = id, with a dark halo that keeps growing), M = 1 and V = √G. That gives V⁴/(G M) = G ≈ 6.674e-11, which is below the lower bound, so Result fails. The proof uses four parts of the hypothesis:
- the deep-MOND limit, which makes v⁴ track the enclosed mass rather than v²r;
- the dark-matter bound, which keeps the total mass within a factor 11/10 of the baryons;
- the a₀ window, which gives the numbers;
- `orbit` and `flat`, which connect all of this to observed rotation speeds.

```lean
/-- Baryonic Tully-Fisher window: for every galaxy, if its enclosed baryonic mass tends to `M`
and its rotation speed tends to `V` at large radius, then
`1.0e-10 · G M ≤ V⁴ ≤ 1.65e-10 · G M` (SI units). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * (w.G * M) ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * (w.G * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result: V⁴/(GM) lies in [1.0e-10, 1.65e-10] for every galaxy and every limit pair (M, V). The upper edge 1.65e-10 = 1.5e-10 × 11/10, which is correctly put down to the 10% dark-matter allowance. One small wording issue: the title says "without dark matter", but the hypothesis allows up to 10%. The body says this openly, so I don't count it as a mismatch.
- **FROM_WILD:** The proof does need the deep-MOND clause. The Newtonian countermodel `wNewt` has V⁴/(GM) = G ≈ 6.7e-11 and fails Result. But Result is close to a restatement of that clause. Once you know law(x) ~ √(a₀x) as x → 0⁺, then v²/r = law(G·M/r²) gives v⁴ → a₀GM in one line of asymptotic algebra. That makes it a direct special case: a point mass at large r. The rest of the hypothesis only does bookkeeping:
  - The 10% dark-matter bound is the 11/10 factor.
  - The a₀ window is the numbers.
  - `flat` gives M > 0. The hypothesis's own "If true" line, rotation fixed by visible matter, already states what Result says.
  - The hypothesis's other two clauses (law(x) ≥ x and the Newtonian limit at large x) are never used. The proof sketch lists the four parts it needs, and neither is among them.
- **Not tested by this model:** The hard empirical tests (wide binaries, clusters, cosmology) are untouched. The model has every galaxy flat with finite baryonic mass by assumption, so its galaxies are effectively point masses at large r. That is exactly the setting where deep-MOND gives the baryonic Tully-Fisher relation (BTFR) by construction.
- **NOVELTY:** This is textbook MOND. V∞⁴ = GMa₀ is Milgrom's 1983 prediction, and MOND was built partly to produce it. The BTFR is standard, and it has even been tested on open clusters. Nothing here is new beyond the numerical window and the 10% dark-matter slack, which are trivial.
- **Search run:** "MOND baryonic Tully-Fisher relation V^4 = G M a0 derivation Milgrom 1983 deep-MOND limit". Results:
  - [The MOND paradigm (arXiv 0801.3133)](https://arxiv.org/pdf/0801.3133) credits V∞⁴ = MGa₀ to Milgrom 1983.
  - [arXiv 2603.03522](https://arxiv.org/pdf/2603.03522) derives V⁴ = GMa₀ from g ≈ √(g_N a₀).
  - [arXiv 1912.00716](https://arxiv.org/pdf/1912.00716) derives the same for a point mass.
  - [arXiv 2510.16520](https://arxiv.org/pdf/2510.16520) covers the deep-MOND regime.
  - Also returned: [arXiv 0810.4065](https://www.arxiv.org/pdf/0810.4065), [arXiv 2301.02829](https://arxiv.org/pdf/2301.02829), [arXiv 0806.2585](https://arxiv.org/pdf/0806.2585), [arXiv 1607.05103](https://arxiv.org/pdf/1607.05103v1), [arXiv 1507.05741](https://pdf.arxiv.org/pdf/1507.05741), [arXiv 2307.10228](https://web3.arxiv.org/pdf/2307.10228).

  I did not read Milgrom's 1983 paper itself; the attribution comes from the reviews above.
- **Verdict:** Don't keep it. It's a correct formalization of a 40-year-old, well-known consequence that falls straight out of the deep-MOND clause.
