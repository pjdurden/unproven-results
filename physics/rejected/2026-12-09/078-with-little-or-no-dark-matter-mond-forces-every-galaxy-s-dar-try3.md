# With little or no dark matter, MOND forces every galaxy's dark mass to stop growing and settle to a finite limit

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [078-with-little-or-no-dark-matter-mond-forces-every-galaxy-s-dar-try3.lean](078-with-little-or-no-dark-matter-mond-forces-every-galaxy-s-dar-try3.lean)

## Result
In every galaxy, the dark mass enclosed within radius r converges to a finite, non-negative limit as r → ∞. Whatever dark matter the hypothesis allows cannot form an extended halo whose enclosed mass keeps growing. It also cannot oscillate. It has to settle to a constant.

The 10% cap by itself only bounds the dark mass. For example, Md(r) = (Mb/20)(1 + sin r) respects the cap but has no limit. Convergence comes from the deep-MOND law acting on the observed flat rotation curves.

## How it follows from the hypothesis
1. Take the MOND scale a₀ (a₀ ≥ 1e-10 > 0), the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺, and the cap Md ≤ Mb/10. From `flat`, take M, V > 0 with Mb → M and v → V.
2. Eventually Mb > 0 and v > 0, because their limits are positive.
3. Let X(r) = G(Mb + Md)/r². Then 0 ≤ X(r) ≤ G·(1.1·Mb)·r⁻², and the right side tends to 0. By squeezing, X → 0. Since X is eventually strictly positive, X → 0 within (0, ∞).
4. Put X into the deep-MOND limit: q(r) = law(X)/√(a₀X) → 1, so q² → 1.
5. Rewrite using the orbit equation law(X) = v²/r and (√(a₀X))² = a₀X. For large r this gives the exact identity (v⁴/(a₀G))/q² = Mb + Md.
6. The left side tends to (V⁴/(a₀G))/1, so the total enclosed mass Mb + Md converges.
7. Subtract Mb → M. Then Md converges to D = V⁴/(a₀G) − M. Also D ≥ 0, because Md ≥ 0 everywhere.

## Why the hypothesis is needed
The Newtonian world `wNewt` (law = id) satisfies every World axiom. In it, the flat curves come from a dark halo with enclosed mass Md(r) = r. That mass grows without bound and has no finite limit, so Result fails. Both wild ingredients are used:
- The cap makes X → 0, which puts the outskirts of every galaxy in the deep-MOND regime.
- The deep-MOND limit turns the flat speed into a fixed total mass.

Without the deep-MOND limit, a growing halo is allowed. Without the cap, X need not go to 0.

```lean
/-- Every galaxy's enclosed dark mass converges to a finite, non-negative limit:
no ever-growing or oscillating dark halo. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Match.** The English claim matches `Result`: for every galaxy, enclosed dark mass tends to some finite D ≥ 0 as r → ∞. The text says it "cannot oscillate" and "cannot keep growing", which is just what convergence means. The sin-example correctly shows the cap alone isn't enough. The extra lines about "both ingredients being used" describe the proof and don't strengthen the claim.

**From wild.** The proof really does use the wild part. The deep-MOND limit `law x ~ √(a₀x)` is what turns the flat speed V into a fixed total mass V⁴/(a₀G). Without it, `wNewt` (law = id, Md(r) = r) meets every World axiom and Result fails. The cap is also needed, because it forces X → 0 and pushes the outskirts into the deep-MOND regime. Nothing here follows from modelling or pure maths alone, so YES.

As a hostile referee, though, I'd say the content is thin. Step 6 is exactly the baryonic Tully–Fisher relation, V⁴ = G·M_total·a₀. Step 7 just subtracts Mb → M to get D = V⁴/(a₀G) − M. That makes Result a one-line corollary of MOND's best-known prediction, and the proof contains nothing new about dark matter. The physics is also nearly empty: under the hypothesis Md ≤ Mb/10 already, so "a dark component of at most 10% of the baryons settles to a constant" adds almost nothing. The sharper statement the proof actually establishes is that the total mass equals V⁴/(a₀G), and that is textbook.

**Novelty.** I ran one search, for the MOND baryonic Tully–Fisher relation V⁴ = G·M·a₀ for flat rotation curves. It confirms the result has been standard since Milgrom 1983: in the deep-MOND regime the asymptotic speed fixes the total mass. Result is a rewording of that.

**Verdict:** it's valid and genuinely depends on the hypothesis, but it's a disguised restatement of BTFR. I wouldn't keep it as a new result.

Sources:
- [Famaey & McGaugh, "MOND – A Review" (arXiv:1405.1695)](https://ar5iv.labs.arxiv.org/html/1405.1695)
- [McGaugh, "The Baryonic Tully-Fisher Relation of Gas Rich Galaxies as a Test of ΛCDM and MOND" (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [Milgrom, MOND review (arXiv:0901.4935)](https://ar5iv.labs.arxiv.org/html/0901.4935)
- [Milgrom, "Theoretical implications of the galactic radial acceleration relation" (arXiv:1802.10211)](https://arxiv.org/pdf/1802.10211)
