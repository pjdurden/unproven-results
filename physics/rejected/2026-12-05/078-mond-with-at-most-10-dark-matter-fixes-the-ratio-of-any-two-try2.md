# MOND with at most 10% dark matter fixes the ratio of any two galaxies' V⁴ to their mass ratio within 10%

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [078-mond-with-at-most-10-dark-matter-fixes-the-ratio-of-any-two-try2.lean](078-mond-with-at-most-10-dark-matter-fixes-the-ratio-of-any-two-try2.lean)

## Result
Take any two rotationally supported galaxies i and j. Let their total baryonic masses be M_i and M_j and their asymptotic flat rotation speeds be V_i and V_j. Then

M_i · V_j⁴ ≤ 1.1 · M_j · V_i⁴.

Swapping i and j gives the matching bound the other way. So (V_i/V_j)⁴ equals M_i/M_j up to a factor of 1.1. Two consequences:
- Two galaxies with the same flat speed have baryonic masses within 10% of each other.
- A galaxy with more than 1.1 times another galaxy's baryons must rotate strictly faster at large radius.

The statement does not involve a₀, G, or any calibration. It compares two galaxies using only their masses and speeds, so it can be tested without knowing either constant. Only the factor 1.1 comes from the theory, and it is set entirely by the dark-matter cap.

## How it follows from the hypothesis
1. **The galaxy's mass is positive.** Fix galaxy i. The `flat` axiom gives some limit M' > 0 for the baryonic mass. Limits are unique, so M = M' > 0. Eventually r > 0 and M/2 < M_b(r) < M + 1.
2. **The Newtonian acceleration goes to zero.** Let x(r) = G(M_b + M_d)/r². The dark-matter cap M_d ≤ M_b/10 gives 0 ≤ x(r) ≤ G · 1.1(M+1)/r² → 0, and eventually x(r) > 0. So x(r) → 0⁺, approaching zero from inside (0, ∞).
3. **The deep-MOND ratio goes to 1.** Compose the deep-MOND clause with step 2. Then Q(r) = law(x)/√(a₀x) → 1.
4. **Exact identity.** From `orbit`, v² = r · law(x). Write law(x) = Q · √(a₀x) and use (√(a₀x))² = a₀x. This gives v⁴ = Q² · a₀ · G · (M_b + M_d). The radius cancels out exactly (lemma `alg4`).
5. **Squeeze.** Since 0 ≤ M_d ≤ M_b/10:
   Q² · a₀G · M_b ≤ v⁴ ≤ Q² · 1.1 · a₀G · M_b.
   Taking limits gives a₀GM ≤ V⁴ ≤ 1.1 · a₀GM (lemma `btf_bounds`), with the same a₀ for every galaxy.
6. **Compare two galaxies.** Multiply the upper bound for galaxy j by M_i ≥ 0, and the lower bound for galaxy i by 1.1 · M_j ≥ 0. The unknown a₀G cancels and leaves M_i V_j⁴ ≤ 1.1 M_j V_i⁴.

## Why the hypothesis is needed
Without the hypothesis, flat rotation curves put no constraint on how the flat speed depends on mass. The world `wFam` shows this:
- Dynamics is Newtonian (law = id).
- Galaxy n has baryonic mass n + 1 and a dark halo M_d = r that keeps growing with radius.
- Every galaxy has the same flat speed √G.

All the modelling axioms hold. But galaxy 1 has twice the baryons of galaxy 0 and the same asymptotic speed, so 2V⁴ ≤ 1.1V⁴ fails.

Both wild parts of the hypothesis are used:
- The deep-MOND limit, with one a₀ shared by all galaxies, makes the radius cancel in step 4 and gives every galaxy the same constant.
- The little-dark-matter clause caps the galaxy-to-galaxy spread at a factor of 1.1.

```lean
/-- Galaxy-to-galaxy baryonic Tully-Fisher rigidity: for any two galaxies with total
baryonic masses `Mi`, `Mj` and asymptotic flat speeds `Vi`, `Vj`,
`Mi · Vj⁴ ≤ 1.1 · Mj · Vi⁴`. It needs no calibration of `a₀` or `G`. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, ∀ Mi Mj Vi Vj : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds Mi) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds Vi) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds Mj) →
    Filter.Tendsto (w.v j) Filter.atTop (nhds Vj) →
    Mi * Vj ^ 4 ≤ (11 / 10 : ℝ) * Mj * Vi ^ 4
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`: for every i, j and every limit Mi, Mj, Vi, Vj, Mi·Vj⁴ ≤ 1.1·Mj·Vi⁴. Both corollaries follow inside `World`:
  - Equal flat speeds plus the bound in both directions give a mass ratio between 1/1.1 and 1.1.
  - The claim "more than 1.1× the baryons means strictly faster rotation" needs Vi > 0. `World.flat` guarantees that, together with limits being unique. Outside `World` that corollary could fail when V = 0.
  - The claim "no a₀ or G" is accurate: they cancel in the comparison.
  - No overclaim.
- **From the wild part.** The bound really does depend on the hypothesis's wild parts. The deep-MOND limit with one a₀ shared by all galaxies makes the radius drop out, and the dark-matter cap sets the factor 1.1. The `wFam` world shows the modelling axioms alone don't give it: Newtonian dynamics with a growing halo breaks the bound. `law x ≥ x` and the Newtonian limit at high acceleration are not used, which is harmless.
  - Hostile caveat: the deep-MOND clause law(x) ~ √(a₀x), combined with `orbit`, is close to a direct encoding of V⁴ = a₀GM. The remaining work is a routine squeeze and limit argument. It is not a restatement, but it is the most immediate consequence of the hypothesis there is.
- **Novelty.** This is the baryonic Tully–Fisher relation, V_f⁴ = G·a₀·M_b. It is MOND's flagship prediction from Milgrom (1983) and has been tested empirically since McGaugh et al. (2000). The two-galaxy ratio form and the 1.1 slack from a 10% dark-matter cap are cosmetic changes. The physical content is textbook. The "no calibration needed" angle is also standard: the BTFR slope of 4 is routinely tested apart from its normalization.
  - Physics caveats the formal model skips: real rotation curves often don't reach the asymptotic deep-MOND regime, MOND has an external-field effect, and there are uncertainties in mass-to-light ratios and gas mass.
- **Verdict.** It is correct and does rest on the hypothesis, but it is a reworded known result. I would not keep it as a new finding.
- **Search:** "MOND prediction baryonic Tully-Fisher relation V^4 = G a0 M Milgrom McGaugh".
- **Sources:**
  - [McGaugh et al. 2000, astro-ph/0003001](https://arxiv.org/abs/astro-ph/0003001)
  - [MOND review, arXiv:2501.17006](https://arxiv.org/pdf/2501.17006)
  - [Milgrom, The MOND paradigm, arXiv:0801.3133](https://arxiv.org/pdf/0801.3133)
  - [Gas-rich BTFR test of ΛCDM and MOND, arXiv:1107.2934](https://arxiv.org/pdf/1107.2934)
  - [SPARC BTFR hidden variables, arXiv:2101.01537](https://arxiv.org/pdf/2101.01537)
  - [arXiv:1704.00780](https://arxiv.org/pdf/1704.00780)
  - [arXiv:1802.10211](https://www.arxiv.org/pdf/1802.10211)
  - [arXiv:2307.10228](https://web3.arxiv.org/pdf/2307.10228)
  - [arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
