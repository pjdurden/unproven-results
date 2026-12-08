# Under MOND, V⁴/M_b is the same for every galaxy to within 10%, whatever the value of a₀ or G

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [078-under-mond-v-m-b-is-the-same-for-every-galaxy-to-within-10-w-try2.lean](078-under-mond-v-m-b-is-the-same-for-every-galaxy-to-within-10-w-try2.lean)

## Result
Take any two galaxies i and j. Let M_i and M_j be their total baryonic masses and V_i and V_j their asymptotic flat rotation speeds. Then

  V_i⁴ · M_j ≤ 1.1 · V_j⁴ · M_i.

So the ratio V⁴/M_b varies by at most a factor of 1.1 across the whole population. The statement contains no free constant: no a₀, no G, no radius, no surface density and no profile shape. Galaxies of the same baryonic mass must have the same flat speed to within 2.4% (since 1.1^(1/4) ≈ 1.024). That holds whether they are compact high-surface-brightness discs or diffuse low-surface-brightness ones. A dark-matter fit gives each galaxy its own halo. This result says no such per-galaxy freedom is left.

## How it follows from the hypothesis
1. Pick a galaxy and write X(r) = G·M_b(r)/r². Because M_b(r) → M > 0, for large r we have r > 0 and M_b(r) > 0. So c·X(r) → 0⁺ for each constant c > 0 (`lim_c`, first part).
2. Write f(x) = law(x)/√(a₀x). The deep-MOND clause says f → 1 as x → 0⁺, so f(c·X(r)) → 1. For large r there is an exact algebraic identity (lemmas `alg` and `alg2`): r²·law(cX)² = f(cX)²·a₀·c·G·M_b(r). Its right side tends to c·a₀·G·M (`lim_c`).
3. The dark-matter clause Md ≤ Mb/10 puts the Newtonian acceleration of all enclosed mass between X and 1.1·X. Since `law` is monotone and positive above zero (law x ≥ x), the orbit equation v⁴ = r²·law(G M_enc/r²)² gives
  r²·law(X)² ≤ v(r)⁴ ≤ r²·law(1.1X)² (`btfr`, inner `key`).
4. Taking limits in step 3 with c = 1 and c = 1.1 from step 2 gives a₀·G·M ≤ V⁴ ≤ 1.1·a₀·G·M (`btfr`).
5. Apply step 4 to galaxy i (upper bound) and galaxy j (lower bound). Multiply them and divide out the common factor a₀·G. That gives V_i⁴·M_j ≤ 1.1·a₀G·M_i·M_j ≤ 1.1·V_j⁴·M_i (`main`). Both a₀ and G cancel. What makes this work is that a single a₀ applies to every galaxy.

## Why the hypothesis is needed
The modelling assumptions (circular orbits plus flat curves with finite baryonic mass) don't imply this. In the world `wDM` the dynamics is Newtonian (`law = id`), every galaxy has baryonic mass 1, and galaxy i has a dark halo M_d = (i+1)·r. Every curve is flat, with V_i⁴ = G²(i+1)². Galaxies 1 and 0 have the same baryons, but their V⁴ differ by a factor of 4, which breaks the bound (`needs`). Two parts of the hypothesis remove this freedom. The deep-MOND limit with one universal a₀ fixes V⁴ in terms of mass, and the ≤10% dark-matter clause stops a halo from adding mass of its own.

```lean
/-- Universal baryonic Tully-Fisher normalization: for any two galaxies with baryonic masses
`M`, `N` and flat speeds `V`, `U`, the ratio `V⁴/M` exceeds `U⁴/N` by at most a factor 1.1.
No constant (`a₀`, `G`) appears. -/
def Result (w : World) : Prop :=
  ∀ (i j : ℕ) (M N V U : ℝ), 0 < M → 0 < N →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds N) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds U) →
    V ^ 4 * N ≤ (11 / 10 : ℝ) * (U ^ 4 * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says V_i⁴·M_j ≤ 1.1·V_j⁴·M_i for every ordered pair of galaxies, where M, N, V, U are the limits of baryonic mass and speed. That means the largest value of V⁴/M_b is at most 1.1 times the smallest, which is what the English claims. The 2.4% figure for equal-mass galaxies follows directly (1.1^(1/4) ≈ 1.024). "No a₀ or G appears" is true of the statement. The HSB/LSB remark and the "no per-galaxy halo freedom" remark are interpretation, not extra claims. Nothing in the English goes beyond the Lean statement.
- **FROM_WILD.** The result depends on the wild part of the hypothesis, used in a real way. You need the deep-MOND limit law(x) ~ √(a₀x) with one a₀ shared by all galaxies, plus the "little or no dark matter" clause Md ≤ Mb/10. The counterexample `wDM` shows the modelling assumptions alone (circular orbits, flat curves, finite baryon mass) don't give the result: a Newtonian world with dark halos M_d = (i+1)·r breaks it by a factor of 4. Two hostile caveats, neither enough to flip this to NO:
  1. The factor 1.1 comes only from the formaliser's 10% dark-matter cutoff. The physics is the exact MOND relation V⁴ = G·M·a₀, and the 1.1 is just slack.
  2. The "If true" line of the hypothesis ("rotation fixed by visible matter alone") already almost states this result. It is the hypothesis's main direct consequence, not a surprising one.
- **NOVELTY: KNOWN.** This is the baryonic Tully-Fisher relation, the best-known MOND prediction. Milgrom (1983) derived V∞⁴ = G·M·a₀ and predicted that low-surface-brightness galaxies share the same normalisation as high-surface-brightness ones. McGaugh et al. (2000) established the relation empirically. Reviews describe it as exact in MOND, with no dependence on surface density. The Lean version adds nothing beyond the 10% slack, which is an artefact of how the formaliser wrote the dark-matter clause.
- **Verdict.** It is a correct, non-trivial formalisation of a textbook result. It is worth keeping as a sanity-check benchmark, but it is not a new finding.
- **Search:** "MOND prediction baryonic Tully-Fisher V^4 = G M a0 Milgrom 1983 McGaugh". I didn't open Milgrom's 1983 paper itself; the attribution comes from secondary sources quoting it.

Sources:
- [McGaugh et al. 2000, The Baryonic Tully-Fisher Relation](https://arxiv.org/abs/astro-ph/0003001)
- [Modified Newtonian Dynamics (MOND) review](https://arxiv.org/pdf/2501.17006)
- [BTFR of gas-rich galaxies as a test of LCDM and MOND](https://arxiv.org/pdf/1107.2934)
- [From dark matter to MOND](https://arxiv.org/pdf/0806.2585)
- [Mining the SPARC database: hidden variables in the BTFR](https://arxiv.org/pdf/2101.01537)
