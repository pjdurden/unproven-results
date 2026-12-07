# MOND fixes the normalization of the baryonic Tully-Fisher relation

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [078-mond-fixes-the-normalization-of-the-baryonic-tully-fisher-re-try1.lean](078-mond-fixes-the-normalization-of-the-baryonic-tully-fisher-re-try1.lean)

## Result
In every galaxy, the asymptotic flat rotation speed V and the total baryonic mass M obey a fourth-power law with a fixed constant:

  1e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M.

This is the baryonic Tully-Fisher relation. V⁴ is set only by the visible mass, up to a factor of 1.65 that holds for every galaxy, and the constant is pinned to the acceleration scale. The spread comes from two things the hypothesis allows: a₀ may lie anywhere in [1.0e-10, 1.5e-10], and dark mass may be up to 10% of baryonic mass. Under Newton plus a dark halo, the ratio V⁴/(G M) can take any value.

## How it follows from the hypothesis
1. Fix galaxy i with baryonic limit M and speed limit V. Limits are unique, so M is the positive limit that `flat` supplies, which gives M > 0. Eventually r > 0 and Mb(r) > 0.
2. Let x(r) = G(Mb + Md)/r² be the Newtonian acceleration. The hypothesis gives Md ≤ Mb/10, so 0 < x(r) ≤ G·(11/10)·Mb(r)·r⁻². The right side tends to G·(11/10)·M·0 = 0. By the squeeze theorem x(r) → 0 from above as r → ∞. This holds only because dark matter is capped. A halo that keeps growing would break it.
3. Feed this into the deep-MOND limit: q(r) = law(x)/√(a₀x) → 1, so q² → 1.
4. Algebra (`alg`): `orbit` gives v² = r·law(x). Squaring and using law(x)² = q²·a₀x, together with r²·x = G(Mb + Md), gives the exact identity v⁴ = a₀·G·(Mb + Md)·q².
5. Sandwich (`bounds`): since 0 ≤ Md ≤ Mb/10, a₀G·Mb·q² ≤ v⁴ ≤ a₀G·(11/10)Mb·q² for all large r.
6. Take limits: the outer sides tend to a₀GM and (11/10)a₀GM, and v⁴ tends to V⁴. So a₀GM ≤ V⁴ ≤ (11/10)a₀GM.
7. The window 1.0e-10 ≤ a₀ ≤ 1.5e-10 then gives the stated constants 1e-10 and 1.65e-10.

## Why the hypothesis is needed
The Newtonian world `wNewt` (law = id, Mb = 1, flat curve from a dark halo that grows linearly) has M = 1 and V = √G. That gives V⁴ = G² ≈ 4.45e-21, which is below 1e-10·G·M ≈ 6.67e-21. So the Result fails there.

The argument uses three parts of the hypothesis:
- The deep-MOND limit, which supplies the √(a₀x) scaling and so the fourth power.
- The dark-matter cap, which forces x → 0 and ties V to M.
- The a₀ window, which sets the constants.

```lean
/-- Baryonic Tully-Fisher relation with a universal normalization: in every galaxy the
asymptotic flat speed `V` and total baryonic mass `M` satisfy
`1e-10 G M ≤ V⁴ ≤ 1.65e-10 G M`. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1 : ℝ) / 10 ^ 10 * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 165 / 10 ^ 12 * w.G * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:
- **MATCH.** The English claim, 1e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M in every galaxy, matches `Result` exactly. The constants check out: 1.0e-10 is the lower end of the a₀ window, and 1.5e-10 × 11/10 = 1.65e-10. The line "under Newton plus a dark halo, the ratio V⁴/(G·M) can take any value" is commentary, not part of `Result`. `notAlways` and the `wNewt` counterexample only show that it fails once. They don't show the ratio can take any value. That overstatement doesn't change the formal claim.
- **FROM_WILD.** `Result` does depend on the contested parts. The deep-MOND limit law(x) ~ √(a₀x) gives the fourth power. The dark-matter cap Md ≤ Mb/10 forces x → 0 and ties V to the visible mass. `wNewt` shows the Result fails when only the modelling assumptions hold, so it isn't free. A hostile caveat: the deep-MOND limit is basically the baryonic Tully-Fisher relation in another form. Feeding x = G·M/r² into √(a₀x) = v²/r gives v⁴ = a₀·G·M directly. So this is close to a restatement plus bookkeeping for the a₀ window and the 10% dark-matter allowance. It is not trivial in Lean, since it needs the limit argument, but it adds very little to the physics. This is a borderline YES.
- **NOVELTY.** This is textbook MOND and well known. The baryonic Tully-Fisher relation V⁴ = G·M·a₀ is the founding prediction of Milgrom's 1983 papers. In his formulation it is close to a postulate, built to reproduce the empirical Tully-Fisher law. McGaugh, Lelli and Schombert tested it against the SPARC galaxy sample. The only new pieces are the explicit 1.65 band, which comes from the a₀ window and the 10% dark-matter allowance, and the formal proof.
- **Verdict.** It is a correct and faithful formalization, but it re-derives Milgrom's own 1983 consequence. It's worth keeping only as a sanity check that the Lean encoding of MOND is right, not as a result.

Searches: one web search, "MOND baryonic Tully-Fisher relation V^4 = G M a0 derivation Milgrom 1983 McGaugh".

Sources:
- [On the relationship between MOND and DM (astro-ph/0401591)](https://arxiv.org/pdf/astro-ph/0401591)
- [From dark matter to MOND (0806.2585)](https://arxiv.org/pdf/0806.2585)
- [MOND as a regime of quantum gravity (1704.00780)](https://arxiv.org/pdf/1704.00780)
- [The Baryonic Tully-Fisher Relation of Galaxies with Extended Rotation Curves](https://ar5iv.labs.arxiv.org/html/astro-ph/0506750)
- [arXiv:1812.03490](https://web3.arxiv.org/pdf/1812.03490)
- [arXiv:2307.10228](https://web3.arxiv.org/pdf/2307.10228)
- [arXiv:1405.1695](https://arxiv.org/pdf/1405.1695.pdf)
