# Low-acceleration gravity forces a baryonic Tully-Fisher law, V⁴ between 1.0e-10·G·M and 1.65e-10·G·M

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [078-low-acceleration-gravity-forces-a-baryonic-tully-fisher-law-try1.lean](078-low-acceleration-gravity-forces-a-baryonic-tully-fisher-law-try1.lean)

## Result
Take any galaxy whose enclosed baryonic mass tends to a total M > 0 and whose rotation speed tends to a flat value V. Then

1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M  (SI units).

So every galaxy's flat rotation speed is fixed by its visible mass alone, up to a narrow factor, and it scales as the fourth root of that mass. This is a baryonic Tully-Fisher law with a universal coefficient. The asymptotic speed does not depend on the galaxy's radius, on how its mass is distributed, or on any dark-matter profile.

## How it follows from the hypothesis
1. Pick a galaxy i. Since M > 0 and Mb(i, r) → M, Mb(i, r) > 0 for all large r. Write T(r) = Mb + Md for the total enclosed mass and x(r) = G·T(r)/r² for the Newtonian acceleration.
2. The little-dark-matter clause gives Md ≤ Mb/10, so 0 ≤ x(r) ≤ G·(11/10)·Mb(r)/r². The right side tends to 0, so x(r) → 0. Also x(r) > 0 for large r, so x(r) → 0⁺.
3. The deep-MOND clause says law(x)/√(a₀x) → 1 as x → 0⁺. Composing it with step 2 gives F(r) := law(x(r))/√(a₀x(r)) → 1 as r → ∞.
4. The orbit equation gives law(x(r)) = v²/r. Also √(a₀x(r)) = √(a₀G·T(r))/r. Therefore F(r) = v²/√(a₀G·T(r)). Since F(r) > 0 eventually, v(r)² ≠ 0, and we can invert: √(a₀G·T(r)) = v(r)²/F(r) → V²/1.
5. Squaring gives a₀·G·T(r) → V⁴. So the total enclosed mass has a limit too, even though this was never assumed.
6. Squeeze: a₀G·Mb ≤ a₀G·T ≤ (11/10)·a₀G·Mb. Taking limits gives a₀GM ≤ V⁴ ≤ (11/10)·a₀GM.
7. Inserting a₀ ∈ [1.0e-10, 1.5e-10] gives the stated window: 1.0e-10 at the bottom and 1.1 × 1.5e-10 = 1.65e-10 at the top.

## Why the hypothesis is needed
Take the Newtonian dark-halo world `wNewt`, where law = id and dark mass grows like r. Its rotation curve is flat with V = √G and M = 1. Then V⁴ = G² ≈ 4.45e-21, which is below 1.0e-10·G ≈ 6.67e-21, so the Result fails. Under Newtonian dynamics the halo sets the asymptotic speed, not the baryons. Two parts of the hypothesis are needed. The √(a₀x) law at low acceleration makes v⁴ track a₀G·M_enc. The cap on dark mass ties M_enc to the baryons.

```lean
/-- Baryonic Tully-Fisher law with a universal coefficient: for every galaxy whose
baryonic mass converges to `M > 0` and whose rotation curve flattens at `V`,
`V⁴` lies between `1.0e-10 · G · M` and `1.65e-10 · G · M`. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ, 0 < M →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * (w.G * M) ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * (w.G * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The displayed inequality, 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M, is exactly what `Result` says, with the same quantifiers: every galaxy i whose Mb tends to M > 0 and whose v tends to V. The prose goes a little further than the formal statement in two places. "Universal coefficient" is really a window of a factor of 1.65 across all worlds. "Fixed by its visible mass alone… independent of any dark-matter profile" is only true because the hypothesis caps dark matter at 10%. These are interpretive overreach, not a different theorem, so I accept the match.
- **FROM_WILD.** The truth of the Result does depend on the hypothesis: `wNewt` shows that without it the inequality fails. But it is a restatement, not a consequence that took work to reach.
  - The deep-MOND clause, law(x) ~ √(a₀x), is the baryonic Tully-Fisher law written in acceleration form. Put x = GM/r² into v²/r = √(a₀GM)/r, the r cancels, and you get v⁴ = a₀GM.
  - Historically, Milgrom chose the √(a₀ g_N) limit precisely so that it would reproduce Tully-Fisher. The literature says the relation "plays the role of a postulate in the original MOND papers" (arXiv:1405.1695).
  - The Lean proof only adds limit bookkeeping on top of that algebra.
  - The numbers in the window aren't a result either. The 1.0e-10 floor is the stipulated lower bound on a₀. The 1.65e-10 ceiling is the stipulated upper bound, 1.5e-10, times 1.1 from the 10% dark-matter cap.
  - The clauses law ≥ x and law(x)/x → 1 (Newton at high acceleration) are never used.
  - Net effect: the wild assumption goes in, and the same assumption comes out with r cancelled. Nothing new about the world is learned.
- **NOVELTY.** v⁴ = G·M·a₀ is the textbook deep-MOND prediction, from Milgrom 1983, and it has been tested at length (McGaugh 2011 and later work). Search: "MOND baryonic Tully-Fisher relation V^4 = G M a0 derivation Milgrom 1983". The search turned up:
  - https://arxiv.org/abs/1405.1695 (Milgrom, "MOND – a review": the relation acts as a postulate in the original papers, and the interpolating function was guided by the empirical Tully-Fisher law)
  - https://arxiv.org/pdf/1107.2934 (McGaugh, the baryonic Tully-Fisher relation of gas-rich galaxies as a test of ΛCDM and MOND)
  - https://arxiv.org/pdf/astro-ph/0401591 (on the relationship between MOND and dark matter)
  - https://arxiv.org/pdf/1704.00780 ("MOND as a regime of quantum gravity")
  - https://arxiv.org/pdf/1607.05103v1
  - https://ar5iv.labs.arxiv.org/html/1812.03490
- **Verdict:** Not worth keeping. It is a known, near-definitional consequence of the hypothesis.
