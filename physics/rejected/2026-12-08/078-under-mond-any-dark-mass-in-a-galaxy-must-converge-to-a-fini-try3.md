# Under MOND, any dark mass in a galaxy must converge to a finite total

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [078-under-mond-any-dark-mass-in-a-galaxy-must-converge-to-a-fini-try3.lean](078-under-mond-any-dark-mass-in-a-galaxy-must-converge-to-a-fini-try3.lean)

## Result
Take a world where MOND holds: Newton above a₀, the deep-MOND law √(a₀x) below it, and a boost that never weakens gravity. In such a world, the dark mass enclosed within radius r of every galaxy converges to a definite finite value as r → ∞.

This is stronger than "dark matter is small". The hypothesis only caps the dark mass at 10% of the baryonic mass. That cap allows a dark component that keeps changing with radius forever, for example one that swings between 0 and M_b/10. MOND rules this out. A flat rotation speed V fixes the asymptotic total enclosed mass, which must equal V⁴/(G a₀). Any dark component therefore has to settle at large radius. The proof never uses the 10% cap, so the conclusion holds even without it.

Newtonian dynamics gives the opposite answer. Flat curves with finite baryons force a dark mass that grows like r and never converges.

## How it follows from the hypothesis
1. From `flat`, the baryonic mass Mb(r) tends to M > 0 and the speed v(r) tends to V. So for large r, both r > 0 and Mb(r) > 0. The Newtonian argument X(r) = G(Mb+Md)/r² is then strictly positive.
2. v²/r tends to 0, because v² stays bounded while r grows.
3. The boost clause gives X ≤ law X = v²/r. Squeezing X between 0 and v²/r shows X(r) → 0, and from strictly positive values. So X(r) → 0⁺.
4. Feed this into the deep-MOND limit: the ratio q(r) = law(X)/√(a₀X) tends to 1.
5. Exact algebra, valid for large r: v² = law(X)·r and √(a₀X) = √(a₀G(Mb+Md))/r. Together these give √(a₀G(Mb+Md)) = v²/q(r).
6. The right-hand side tends to V²/1. So √(a₀G·(total mass)) → V², and the total mass tends to V⁴/(a₀G).
7. Subtract Mb → M. This gives Md(r) → V⁴/(a₀G) − M, which is a finite limit.

## Why the hypothesis is needed
In the Newtonian world `wNewt` (law = id), flat rotation curves are produced by a dark halo Md(r) = max(r, 0). This mass grows without bound, so it has no finite limit. The modelling assumptions alone (circular orbits, flat curves, finite baryonic mass) are therefore satisfied while Result fails. What makes the result true is the deep-MOND limit, together with the boost law x ≥ x, which pins the total mass to the flat speed.

```lean
/-- In every galaxy the enclosed dark mass converges to a finite value at large radius. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** Result says that for every galaxy i there is a real D with Md(i, r) → D as r → ∞. The English headline says the same thing: any dark mass converges to a finite total. The specific limit V⁴/(a₀G) − M and the remark that the 10% cap is never used are commentary on the proof. They are not extra claims inside Result. The English says nothing about the sign of the limit. That is correct, since Result doesn't fix one (the limit could even be negative, with the 10% cap removed).
- **From the wild part.** The 10% cap plus Mb → M only makes Md bounded. It does not make Md converge, so the conclusion doesn't come cheaply from the cap. The modelling assumptions alone fail too: wNewt (law = id, Md = r) meets orbit and flat, and Result is false there. The proof works only through the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺. That is the core of the MOND hypothesis.
  - The boost clause (x ≤ law x) is only a helper that forces x → 0⁺. Any law with sublinear growth near 0 and a fixed coefficient would give the same result. So the result rests on the "law ~ √(a₀x)" form, which is the wild part. It does not depend on the particular value of a₀ or on Newtonian behaviour at high acceleration.
- **Hostile assessment.** Result is just the asymptotic baryonic Tully–Fisher relation V⁴ = G·M_total·a₀ run in reverse: a flat V fixes the total mass, so the total mass converges. "Dark mass converges" is then "total converges minus baryons converge." It also adds almost nothing physically. Under the hypothesis the dark mass is already capped at Mb/10, and if MOND is true the expected answer is no dark mass at all. Saying that a mass with no physical role must settle to a limit is not a new prediction anyone can test. The interesting-sounding point, that the 10% cap allows oscillation and MOND rules it out, is a footnote about how the formalization was set up, not about physics.
- **Novelty.** The relation V∞⁴ = G·M·a₀, with the asymptotic speed depending only on total mass, goes back to Milgrom 1983 and appears in standard reviews. Search: "MOND asymptotic flat rotation velocity determines total mass V^4 = G M a0 Milgrom 1983 baryonic Tully-Fisher derivation". Sources found:
  - [Famaey & McGaugh review, arXiv:1112.3960](https://arxiv.org/pdf/1112.3960)
  - [Milgrom, MOND pedagogical review, astro-ph/0112069](https://arxiv.org/pdf/astro-ph/0112069)
  - [Milgrom, arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
  - [Sanders, "From dark matter to MOND", arXiv:0806.2585](https://arxiv.org/pdf/0806.2585)
  - [arXiv:2004.04012](https://arxiv.org/pdf/2004.04012)
- **Verdict.** It is correct and it does depend on the hypothesis, but it is a known corollary of the baryonic Tully–Fisher relation that adds little physics. Not worth keeping as a new result.
