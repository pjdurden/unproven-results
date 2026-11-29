# Low-acceleration modified gravity forces a fixed-normalization baryonic Tully-Fisher law V⁴ ∝ G·M_b

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [078-low-acceleration-modified-gravity-forces-a-fixed-normalizati-try1.lean](078-low-acceleration-modified-gravity-forces-a-fixed-normalizati-try1.lean)

## Result
Take any galaxy whose enclosed baryonic mass tends to a positive limit M and whose rotation speed tends to a limit V. Then

  1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M  (SI units).

So the fourth power of the asymptotic flat rotation speed is set by the visible mass alone, through one universal acceleration constant. That constant lies in a window about 1.65 times wide, and the bound holds for any radial mass profile. In a Newtonian world with dark halos, V⁴/(G M) can take any value. Here it is held to a narrow band set by a₀. This is a baryonic Tully-Fisher relation with an exponent of exactly 4 and a predicted normalization.

## How it follows from the hypothesis
1. Fix a₀ ∈ [1.0e-10, 1.5e-10] and a galaxy with M_b → M > 0 and v → V. For large r, r > 0 and M_b(r) > M/2.
2. The dark mass satisfies M_d ≤ M_b/10, so the total enclosed mass S(r) = M_b + M_d lies between M_b and 1.1·M_b. By squeezing, x(r) = G S(r)/r² → 0. Also x(r) > 0 for large r, so x(r) → 0⁺.
3. Combining this with the deep-MOND limit gives q(r) = law(x)/√(a₀ x) → 1 as r → ∞.
4. For large r, the orbit equation gives v² = r·law(x), and (√(a₀x))² = a₀ G S / r². Together these give the exact identity S(r) = v(r)⁴ / (a₀ G q(r)²). No factor vanishes, because law(x) ≥ x > 0.
5. Taking limits, S(r) → K = V⁴/(a₀ G). So the asymptotic flat speed satisfies V⁴ = a₀ G K exactly.
6. Since M_b ≤ S ≤ 1.1 M_b at every radius, the limits give M ≤ K ≤ 1.1 M.
7. Combining this with 1.0e-10 ≤ a₀ ≤ 1.5e-10 gives 1.0e-10 G M ≤ V⁴ ≤ 1.5e-10 · 1.1 · G M = 1.65e-10 G M.

## Why the hypothesis is needed
Take the Newtonian world `wNewt`, where law = id and the dark halo's mass grows linearly with radius. There the baryonic mass is M = 1 and the flat speed is V = √G. Then V⁴ = G² = 6.674e-11 · G · M, which is below the lower bound 1.0e-10 · G · M. So the Result fails there.

The result needs two parts of the hypothesis:
* The deep-MOND limit turns a flat curve into V⁴ = a₀ G M_total, with exponent 4.
* The near-absence of dark matter ties M_total to the visible mass.

Without both, flat curves allow any V for a given M.

```lean
/-- Baryonic Tully-Fisher with fixed normalization: for every galaxy whose baryonic mass
tends to `M > 0` and whose rotation speed tends to `V`, `V⁴ / (G M)` lies in
`[1.0e-10, 1.65e-10]` m/s². -/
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
- **MATCH:** The English headline says exactly what Result says. For every galaxy where M_b → M > 0 and v → V, we get 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M. "Holds for any radial mass profile" is accurate, because Result puts no condition on the profile. "In a Newtonian world V⁴/(GM) can take any value" goes slightly beyond Result, but it sits in the commentary and is backed by the `wNewt` counterexample, so it is not an overclaim about Result. Result also forces V > 0, which is consistent with the English.
- **FROM_WILD:** Result depends on two of the wild clauses. The deep-MOND limit law(x) ~ √(a₀x) as x → 0⁺ produces the exponent 4 and ties the normalization to a₀. The "≤10% dark matter" clause ties the total mass to the baryons. Neither the modelling assumptions nor plain mathematics give Result: `wNewt` satisfies every World axiom and still breaks it. So the hypothesis is doing real work.
  - The derivation is short, though: it is the textbook one-line deep-MOND argument dressed up with limits.
  - The width of the band (1.65×) is an artifact of the chosen a₀ window [1.0, 1.5]e-10 and the arbitrary 10% dark-matter allowance. It is not physics.
  - The Newton-regime clauses (law ≥ x and law/x → 1 at large x) play no part.
- **NOVELTY:** This is MOND's best-known prediction, from Milgrom 1983. Deep MOND with circular orbits gives V⁴ = G·M_b·a₀ for the asymptotic flat speed, with no intrinsic scatter. The baryonic Tully-Fisher relation has been tested against this for decades (McGaugh et al., SPARC), and fits give a₀ ≈ 1.2e-10. Formalizing it in Lean adds rigor but no new physics. **Verdict:** a correct, non-trivial consequence of the wild clauses, but a well-known result. Worth keeping only as a sanity-check formalization, not as a finding.
- **Search:** "MOND predicts baryonic Tully-Fisher relation V^4 = G M a0 Milgrom".

Sources:
- [MOND review (arXiv 2501.17006)](https://arxiv.org/pdf/2501.17006)
- [The Baryonic Tully-Fisher Relation of Gas Rich Galaxies as a Test of LCDM and MOND (arXiv 1107.2934)](https://arxiv.org/pdf/1107.2934)
- [Theoretical implications of the galactic radial acceleration relation (arXiv 1802.10211)](https://arxiv.org/pdf/1802.10211)
- [Mining the SPARC Galaxy Database: BTFR (arXiv 2101.01537)](https://arxiv.org/pdf/2101.01537)
- [MOND and the dark baryons (arXiv 0901.4935)](https://arxiv.org/pdf/0901.4935)
- [A Critique of Covariant Emergent Gravity (arXiv 2003.10410)](https://arxiv.org/pdf/2003.10410)
