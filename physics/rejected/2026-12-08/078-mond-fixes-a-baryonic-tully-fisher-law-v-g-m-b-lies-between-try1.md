# MOND fixes a baryonic Tully-Fisher law: V⁴/(G M_b) lies between 1.0e-10 and 1.65e-10 m/s²

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [078-mond-fixes-a-baryonic-tully-fisher-law-v-g-m-b-lies-between-try1.lean](078-mond-fixes-a-baryonic-tully-fisher-law-v-g-m-b-lies-between-try1.lean)

## Result
Take any galaxy in a world that satisfies the hypothesis. Let its enclosed baryonic mass tend to M > 0 and its rotation speed tend to V as r → ∞. Then

  1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M.

So the fourth power of the flat rotation speed is set by the total visible mass alone, through one universal acceleration of about 10⁻¹⁰ m/s². This is the baryonic Tully-Fisher relation, with an explicit numerical window. The window's width comes from the uncertainty in a₀ and the 10% allowance for dark matter. Nothing about the inner mass profile matters, and the result holds even though dark mass is never assumed to converge.

## How it follows from the hypothesis
1. Unpack the hypothesis: a₀ ∈ [1.0e-10, 1.5e-10], `law x ≥ x` for x > 0, `law x / √(a₀x) → 1` as x → 0⁺, and `Md ≤ Mb/10` at every radius.
2. Let T(r) = Mb + Md. The Newtonian acceleration is X(r) = G T(r)/r². It is squeezed between 0 and G(Mb + Mb/10)/r², and the upper bound tends to 0. So X(r) → 0.
3. Eventually r > 0 and Mb(r) > 0 (because Mb → M > 0), so X(r) > 0. Hence X → 0 within (0, ∞), and composing with the deep-MOND limit gives f(r) = law(X)/√(a₀X) → 1.
4. For each large r there is an exact algebraic identity (lemma `algId`). The orbit equation gives v² = law(X)·r. Since √(a₀X)·r = √(a₀ G T), we get v²/f = √(a₀ G T). The boost `law X ≥ X > 0` keeps every denominator nonzero.
5. v² → V² and f → 1, so √(a₀ G T(r)) → V². Squaring gives a₀ G T(r) → V⁴.
6. Mb ≤ T ≤ (11/10)·Mb holds for r > 0, by the little-dark-matter clause. Passing to limits gives a₀GM ≤ V⁴ ≤ (11/10)·a₀GM.
7. Put in the window for a₀: 1.0e-10·GM ≤ a₀GM, and (11/10)·a₀ ≤ 1.65e-10.

## Why the hypothesis is needed
Without the hypothesis, the flat speed V and the baryonic mass M are unrelated. In the Newtonian world `wNewt`, a linearly growing dark halo flattens the curve: M = 1 and V = √G, so V⁴ = G² = 6.674e-11·(G·M). That is below 1.0e-10·G·M, so the Result fails there (`needs`). Steps 3 to 5 need the deep-MOND limit, which turns a 1/r² acceleration into a speed that depends on mass. Step 6 needs the near-absence of dark matter. Step 7 needs the stated range for a₀.

```lean
/-- Baryonic Tully-Fisher law with a numerical window: in every galaxy, the asymptotic
flat speed `V` and the total baryonic mass `M` satisfy `1.0e-10 G M ≤ V⁴ ≤ 1.65e-10 G M`. -/
def Result (w : World) : Prop :=
  ∀ (i : ℕ) (M V : ℝ), 0 < M →
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * (w.G * M) ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * (w.G * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches `Result`. For every galaxy whose baryonic mass tends to M > 0 and whose speed tends to V, it gives 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M. The window comes from a₀ ∈ [1.0, 1.5]e-10 and the 11/10 dark-matter factor. The extra lines say the inner profile doesn't matter and Md need not converge. Both are true of the formal statement and don't claim more than it.
- **From the wild part.** The result really depends on the MOND parts of the hypothesis. The deep-MOND limit `law x / √(a₀x) → 1` is what turns the Newtonian X = GT/r² → 0 into v² → √(a₀GT). The `Md ≤ Mb/10` clause is what ties V to the baryonic mass. `wNewt` shows that the modelling assumptions alone (`orbit` and `flat`) don't give the result. There, a linearly growing halo makes V⁴ = 6.674e-11·GM, which is below the window. So the result is not known maths, not a consequence of the modelling, and not a trivial use of the hypothesis.
- **Weak point.** The deep-MOND clause is the BTFR for a point mass in limit form. Milgrom picked that asymptotic law precisely so this would come out. Reviews note that v⁴ = GMa₀ "plays the role of a postulate in the original MOND papers." The Lean proof adds the limit handling and the numerical window, which is careful but routine. I count this as a real consequence rather than a restatement, but only just.
- **Novelty.** This is the best-known consequence of MOND: v²/r = √(a₀GM/r²) gives v⁴ = GMa₀. Milgrom derived it and predicted it in 1983, including that low-surface-brightness galaxies should share the same normalization. It has been tested many times since, e.g. McGaugh 2011 on gas-rich galaxies. The only new parts are the specific numerical window and the 10% dark-matter slack. Those are bookkeeping, not physics.
- **Verdict:** a correct formalization of a textbook result. Worth keeping only as a check that the MOND hypothesis is set up correctly, not as a finding.
- **Search:** "MOND baryonic Tully-Fisher relation V^4 = G M a0 derivation Milgrom 1983".

Sources:
- [Milgrom, "MOND – a review" (arXiv:1405.1695)](https://arxiv.org/pdf/1405.1695)
- [McGaugh, "The Baryonic Tully-Fisher Relation of Gas Rich Galaxies as a Test of ΛCDM and MOND" (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [On the relationship between MOND and DM (astro-ph/0401591)](https://arxiv.org/pdf/astro-ph/0401591)
- [MOND as a regime of quantum gravity (arXiv:1704.00780)](https://arxiv.org/pdf/1704.00780)
- [arXiv:1607.05103](https://web3.arxiv.org/pdf/1607.05103)
