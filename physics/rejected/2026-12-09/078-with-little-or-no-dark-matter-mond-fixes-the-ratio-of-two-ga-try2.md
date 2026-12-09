# With little or no dark matter, MOND fixes the ratio of two galaxies' flat speeds from their baryonic masses alone

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [078-with-little-or-no-dark-matter-mond-fixes-the-ratio-of-two-ga-try2.lean](078-with-little-or-no-dark-matter-mond-fixes-the-ratio-of-two-ga-try2.lean)

## Result
Take any two galaxies i and j. Say their baryonic masses converge to M > 0 and N > 0, and their rotation speeds converge to V and U. Then

  V⁴ · N ≤ 1.1 · U⁴ · M.

Swapping i and j gives the other side, so (V/U)⁴ always lies between (M/N)/1.1 and 1.1·(M/N). The bound does not involve G, a₀, any halo parameter or the unit system. So two galaxies with the same baryonic mass must have flat speeds within 1.1^(1/4), about 2.4%, of each other, whatever their size, surface density or formation history. This is a statement about how far the speed-mass relation can scatter between galaxies. It is not the value of its normalization.

## How it follows from the hypothesis
1. **Acceleration variable.** Let x_i(r) = G(M_b + M_d)/r². Dark mass is at most 10% of baryonic mass, so 0 ≤ x_i(r) ≤ 1.1·G·M_b(r)·r⁻². Because M_b → M and r⁻² → 0, the squeeze theorem gives x_i(r) → 0 as r → ∞.
2. **The limit is approached from above.** Eventually M_b(r) > M/2 > 0, so x_i(r) > 0. This means x_i(r) → 0⁺, which is the domain of the deep-MOND limit.
3. **Use the deep-MOND limit.** Composing gives q(r) = law(x_i(r))/√(a₀ x_i(r)) → 1.
4. **Exact identity.** From the orbit equation v² = r·law(x), the relation q²·a₀x = law(x)², and x·r² = G(M_b + M_d), we get v(r)⁴ = q(r)² · a₀ G (M_b(r) + M_d(r)) for every large r. The proof is a single `linear_combination`.
5. **Sandwich and take limits.** Since M_b ≤ M_b + M_d ≤ 1.1 M_b, we have q²·a₀G·M_b ≤ v⁴ ≤ q²·a₀G·1.1·M_b. Taking limits gives a₀GM ≤ V⁴ ≤ 1.1·a₀GM.
6. **Remove the constants.** Apply step 5 to galaxy i (upper bound) and galaxy j (lower bound). Then V⁴N ≤ 1.1·a₀G·MN ≤ 1.1·U⁴M. The unknown product a₀G cancels.

## Why the hypothesis is needed
In Newtonian dynamics with dark halos, the halo of each galaxy can be tuned separately. The world `wTwo` has law = id, G = 1 and every galaxy has baryonic mass 1. Galaxy i has halo (i+1)·r and speed √(1/r + i + 1). This world satisfies `orbit` and `flat`. Galaxies 0 and 1 have equal baryonic mass but V⁴ = 4 and U⁴ = 1, and 4 ≤ 1.1 is false. The failure comes from the freedom of the halo. It does not depend on the units or on the value of G. The proof also never uses the a₀ window or law(x) ≥ x. What carries the result is a single universal deep-MOND law together with the cap on dark matter.

```lean
/-- Speed-ratio law: for any two galaxies whose baryonic masses converge to `M, N > 0`
and whose rotation speeds converge to `V, U`, we have `V⁴ N ≤ 1.1 · U⁴ M`
(and symmetrically), with no dependence on `G`, on any acceleration scale, or on units. -/
def Result (w : World) : Prop :=
  ∀ (i j : ℕ) (M N V U : ℝ), 0 < M → 0 < N →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds N) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds U) →
    V ^ 4 * N ≤ (11 / 10 : ℝ) * U ^ 4 * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`. 1.1^(1/4) ≈ 1.0241, so "within about 2.4%" is correct. Swapping i and j does give the lower bound (V/U)⁴ ≥ (M/N)/1.1, because i and j are universally quantified. The English calls it a "speed-ratio" bound, but the Lean bounds V⁴ (the fourth power of the speed), and the English says so. The claim that there is no dependence on G, a₀ or units is literally true of the statement. One small point: the "why needed" witness `wTwo` is described but not shown here. The `notAlways` witness `wNewt` only breaks the dark-matter cap. Neither affects MATCH.
- **From wild.** The result really does need both wild parts: the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺, and the cap Md ≤ Mb/10. Without the cap, a free halo breaks it. Without the deep-MOND limit, law = id with Md ≤ 0.1 Mb gives Keplerian falloff, which contradicts V > 0 in `flat`. So in a Newtonian world with this cap, `flat` itself is inconsistent. The proof does not rest on trivial instantiation, and it does not use the a₀ window or law ≥ x. My hostile point is that it is a weak form, with scatter loosened by the 10% dark-matter slack, of the most famous consequence of the hypothesis. It is a corollary, not a restatement, so I answer YES, but it adds nothing physically.
- **Novelty.** This is the baryonic Tully–Fisher relation, V_f⁴ = G·M_b·a₀, which Milgrom (1983) derived from the deep-MOND limit. He also predicted that it has no intrinsic scatter and is the same for low- and high-surface-brightness galaxies. Taking the ratio between two galaxies to cancel a₀G is trivial. The "≤1.1" scatter bound is just the BTFR with a ≤10% dark mass fraction added. This is textbook MOND (Famaey & McGaugh's review, McGaugh's BTFR tests). The Lean formalization is careful, with limits taken from 0⁺ and a squeeze argument, but the physics is not new. Verdict: well formalized, but not worth keeping as a novel result.
- **Search:** "MOND baryonic Tully-Fisher relation V^4 = G M a0 exact prediction Milgrom 1983".

Sources:
- [MOND – A Review (Famaey & McGaugh), arXiv:1405.1695](https://ar5iv.labs.arxiv.org/html/1405.1695)
- [The Baryonic Tully-Fisher Relation of Gas Rich Galaxies as a Test of ΛCDM and MOND, arXiv:1107.2934](https://arxiv.org/pdf/1107.2934)
- [arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
- [Theoretical implications of the galactic radial acceleration relation, arXiv:1802.10211](https://arxiv.org/pdf/1802.10211)
- [Mining the SPARC database: hidden variables in the BTFR, arXiv:2101.01537](https://arxiv.org/pdf/2101.01537)
