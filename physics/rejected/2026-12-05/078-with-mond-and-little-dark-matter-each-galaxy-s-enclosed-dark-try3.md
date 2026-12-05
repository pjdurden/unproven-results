# With MOND and little dark matter, each galaxy's enclosed dark mass converges at large radius

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [078-with-mond-and-little-dark-matter-each-galaxy-s-enclosed-dark-try3.lean](078-with-mond-and-little-dark-matter-each-galaxy-s-enclosed-dark-try3.lean)

## Result
Take any world that satisfies the hypothesis. In every galaxy, the dark mass enclosed within radius r tends to a finite limit as r goes to infinity.

The hypothesis does not say this directly. It only caps dark mass at 10% of baryonic mass at each radius. On its own, that cap would still allow a dark component that keeps oscillating between 0 and M/10 at large radius and never settles. The flat rotation curve combined with the deep-MOND law rules that out. It forces the total enclosed mass to converge to V⁴/(a₀G), so the dark mass converges to V⁴/(a₀G) − M.

Compare Newtonian dynamics. There a flat curve requires the enclosed dark mass to grow without bound, like V²r/G. So the result separates the two pictures: under MOND, any leftover dark matter must be a finite halo that settles to a fixed total.

## How it follows from the hypothesis
1. From `flat`, galaxy i has baryonic mass Mb → M > 0 and speed v → V > 0. So eventually Mb > 0, v > 0 and r > 0.
2. Write T(r) = Mb + Md for the total enclosed mass and x(r) = G·T/r² for the Newtonian acceleration. Then x(r) > 0 eventually, because Md ≥ 0.
3. The observed acceleration v²/r tends to V²·0 = 0.
4. The hypothesis gives law(x) ≥ x (dynamics is never weaker than Newton's). With `orbit`, this gives 0 < x(r) ≤ v²/r. By squeezing, x(r) → 0 from above, which is the deep-MOND regime.
5. Applying the deep-MOND limit along x(r) gives law(x)/√(a₀x) → 1. Squaring gives q(r) → 1.
6. Eventually, using `orbit` and (√(a₀x))² = a₀x, the total mass is T(r) = v⁴ / (a₀G·q(r)). The right side tends to V⁴/(a₀G).
7. Then Md = T − Mb tends to V⁴/(a₀G) − M.

## Why the hypothesis is needed
In the Newtonian world `wNewt`, the flat rotation curve is explained by a dark halo with Md(r) = r, which grows without bound. That world satisfies every modelling axiom, but its dark mass has no limit, so Result fails. The two parts of the hypothesis that make the proof work are:
- the boost law(x) ≥ x, which pushes outer orbits into the low-acceleration regime;
- the deep-MOND form law(x) ~ √(a₀x), which turns a flat speed into a fixed total mass.

```lean
/-- Every galaxy's enclosed dark mass converges to a finite limit at large radius. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline says each galaxy's enclosed dark mass tends to a finite limit at large radius. That is exactly what `Result` states: for every i there is a D with Md i r → D. The explanation also names the limit, V⁴/(a₀G) − M, which `Result` itself does not state. It is presented as how the proof works, not as part of the claim, so the claim does not overreach.
- **From the wild part.** The result depends on the MOND-specific clauses. The modelling axioms alone don't give it: `wNewt` satisfies `orbit` and `flat`, yet its dark mass Md = r grows without bound. The 10% dark-matter cap alone doesn't give it either, because Md ≤ Mb/10 together with Mb → M only bounds Md; it could still oscillate. The proof needs two of the MOND clauses:
  - the boost law(x) ≥ x, which forces the Newtonian acceleration x(r) → 0⁺;
  - the deep-MOND asymptote law(x) ~ √(a₀x), which turns a flat speed V into a fixed total mass V⁴/(a₀G).

  So the wild part does real work, and it is not just instantiated or decorative.
- **Why it is still weak.** The result is the standard deep-MOND consequence V∞⁴ = G·M_total·a₀ (the baryonic Tully–Fisher relation), solved for total mass, with "dark mass" defined as total minus baryons. It is a reformulation of something built into MOND. Reviews call the M ∝ V⁴ relation "built into" MOND rather than a genuine prediction.
- **Physics criticism.** Under this hypothesis, any dark matter left over must be a finite 0–10% top-up whose total is fixed by BTFR. That is a bookkeeping consequence, not a new testable statement.
- **Model criticism.** `Md` is effectively a catch-all for whatever mass `orbit` needs beyond the baryons. Convergence of Md therefore just repeats that BTFR holds exactly in this idealized point-mass model with flat curves.
- **Verdict.** The formalization is correct, and it does depend on the wild clauses. But the content is textbook MOND (Milgrom 1983; Sanders & McGaugh 2002), so it is low value and probably not worth keeping as a new result.
- **Search run.** "MOND flat rotation curve asymptotic velocity V^4 = G M a0 baryonic Tully-Fisher total mass finite". Every source I found derives V⁴ = GMa₀ from the deep-MOND limit with flat curves, which gives a finite total mass.

Sources:
- [Modified Newtonian dynamics and its implications (astro-ph/0106558)](https://arxiv.org/pdf/astro-ph/0106558)
- [From dark matter to MOND (0806.2585)](https://arxiv.org/pdf/0806.2585)
- [Modified Newtonian Dynamics (MOND) review (2501.17006)](https://arxiv.org/pdf/2501.17006)
- [Mass Discrepancy-Acceleration Relation (astro-ph/0403610)](https://arxiv.org/pdf/astro-ph/0403610)
- [Newtonian Fractional-Dimension Gravity and MOND (2003.05784)](https://arxiv.org/pdf/2003.05784)
- [Dimensional analysis of the baryonic Tully-Fisher relation (2004.04012)](https://arxiv.org/pdf/2004.04012)
