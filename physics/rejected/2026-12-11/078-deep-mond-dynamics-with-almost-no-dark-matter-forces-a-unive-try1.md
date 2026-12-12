# Deep-MOND dynamics with almost no dark matter forces a universal baryonic Tully-Fisher law

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [078-deep-mond-dynamics-with-almost-no-dark-matter-forces-a-unive-try1.lean](078-deep-mond-dynamics-with-almost-no-dark-matter-forces-a-unive-try1.lean)

## Result

There is one constant a, between 1.0e-10 and 1.5e-10 m/s², that is the same for every galaxy. For each galaxy with total baryonic mass M and asymptotic flat rotation speed V:

  a · G · M ≤ V⁴ ≤ (11/10) · a · G · M.

So the visible mass alone fixes the fourth power of the flat rotation speed, up to a 10% band. The factor in front is the same for all galaxies. This is the baryonic Tully-Fisher relation, and it comes with a numerical window for its slope. Under Newtonian dynamics nothing ties V to M like this.

## How it follows from the hypothesis

1. **Total mass is positive.** `flat` gives each galaxy a positive limit for its baryonic mass. Limits are unique, so the limit M of `Mb i` is that positive number.
2. **The Newtonian acceleration goes to 0⁺.** Write M_enc = Mb + Md. Far out, Mb lies between M/2 and 2M, and the dark-matter bound gives Md ≤ Mb/10. So 0 ≤ x(r) = G·M_enc/r² ≤ 3GM/r² → 0, and x(r) > 0 eventually. Together these give x(r) → 0 inside (0, ∞).
3. **The deep-MOND ratio goes to 1 along the orbit.** Compose the hypothesis limit law(x)/√(a x) → 1 (as x → 0⁺) with step 2. This gives q(r) := law(x(r))/√(a x(r)) → 1 as r → ∞.
4. **An exact identity at each radius** (`key_id`). The orbit law gives v²/r = law(x), and √(a x)² = a·G·M_enc/r². Together they give v⁴ = q² · a·G·M_enc at every radius r > 0 where M_enc > 0.
5. **A 10% band from the low dark-matter fraction** (`bounds_aux`). Since Mb ≤ M_enc ≤ (11/10)Mb, we have q²·aG·Mb ≤ v⁴ ≤ (11/10)·q²·aG·Mb for all large r.
6. **Take limits.** q²·aG·Mb → aGM and v⁴ → V⁴. Limits preserve non-strict inequalities, so aGM ≤ V⁴ ≤ (11/10)·aGM. The constant a is the hypothesis's a₀, so it is the same for every galaxy.

## Why the hypothesis is needed

The Newtonian world `wNewt` has a growing dark halo. There M = 1, V = √G and V⁴ = G². The Result would need a·G ≤ G² for some a ≥ 1.0e-10. That would mean G ≥ 1.0e-10, but G = 6.674e-11, so Result fails. Both parts of the hypothesis do real work. The deep-MOND limit turns the orbit law into V⁴ ∝ M_enc. The bound of at most 10% dark matter then replaces M_enc by the visible mass.

```lean
/-- Baryonic Tully-Fisher law: a single acceleration constant `a` in the MOND window
such that, for every galaxy with total baryonic mass `M` and flat speed `V`,
`a G M ≤ V⁴ ≤ (11/10) a G M`. -/
def Result (w : World) : Prop :=
  ∃ a : ℝ, (1.0e-10 : ℝ) ≤ a ∧ a ≤ (1.5e-10 : ℝ) ∧
    ∀ (i : ℕ) (M V : ℝ),
      Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
      Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
      a * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ 11 / 10 * (a * w.G * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The main English statement matches `Result`. Both say there is one constant a in [1.0e-10, 1.5e-10], the same for every galaxy, with aGM ≤ V⁴ ≤ (11/10)aGM for each galaxy's limiting baryonic mass M and flat speed V. "Under Newtonian dynamics nothing ties V to M like this" goes slightly beyond `Result`. The `wNewt` counterexample only backs it for that one model, but it is commentary and not part of what is proved.
- **FROM_WILD:** Strictly, the result does use the wild part. Without the deep-MOND limit and the dark-matter cap it fails, as `wNewt` shows. But I'd call it a near-restatement, so I answer NO:
  - **The deep-MOND clause is the result in disguise.** The clause law(x) ~ √(a₀x) as x → 0⁺ is the Milgrom ansatz, and he built it to give flat curves with V⁴ = a₀GM. Putting it into v²/r = law(GM/r²) gives V⁴ = a₀GM in one line. The Lean proof just carries that limit through.
  - **The 10% band is copied from an assumption.** The factor 11/10 comes straight from the assumed cap Md ≤ Mb/10, so it is not a prediction.
  - **Several hypothesis clauses are never used.** law(x) ≥ x and law(x)/x → 1 as x → ∞ play no part. The "no dark matter" clause is used only to swap M_enc for Mb.
  - **The window on a is not derived.** It only works because a₀ is given that same window in the hypothesis.
  - **What `Result` amounts to.** It is the deep-MOND limit plus "no dark matter", rewritten as the baryonic Tully-Fisher relation (BTFR). It is the standard textbook consequence, and the hypothesis entry already lists it as "If true… [derived in literature]".
- **NOVELTY:** Known since Milgrom (1983). In deep MOND, V⁴ = G M a₀, exact with no intrinsic scatter, and the normalisation is set by a₀. McGaugh tested it observationally (2000, 2005, 2011). The only difference here is a 10% band, and that band is fed in through the dark-matter assumption.
- **Verdict:** Not worth keeping as a new result. It is a correct formalisation of a 40-year-old derivation that its own premises were designed to produce.
- **Search:** "MOND deep limit implies baryonic Tully-Fisher V^4 = a0 G M Milgrom 1983 McGaugh". I didn't find the original 1983 paper, so the Milgrom attributions come through the secondary sources below.

Sources:
- [Milgrom review, arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
- [McGaugh, BTFR of gas-rich galaxies as a test of ΛCDM and MOND, arXiv:1107.2934](https://arxiv.org/pdf/1107.2934)
- [Dark matter vs modified dynamics: reaction vs prediction, arXiv:1912.00716](https://arxiv.org/pdf/1912.00716)
- [Galaxy interactions: DM vs MOND, arXiv:1601.01240](https://arxiv.org/pdf/1601.01240)
- [NGC 4636 globular clusters (McGaugh 2005 BTFR calibration), arXiv:1205.2093](https://arxiv.org/pdf/1205.2093)
