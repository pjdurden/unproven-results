# MOND fixes the zero point and the scatter of the baryonic Tully–Fisher relation

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [078-mond-fixes-the-zero-point-and-the-scatter-of-the-baryonic-tu-try3.lean](078-mond-fixes-the-zero-point-and-the-scatter-of-the-baryonic-tu-try3.lean)

## Result
Take any World where the hypothesis holds, and any galaxy with total baryonic mass M and asymptotic rotation speed V. Then

  1.0×10⁻¹⁰ m/s² ≤ V⁴/(G M) ≤ 1.65×10⁻¹⁰ m/s².

Also, for any two galaxies (M, V) and (M', V'):

  V⁴ M' ≤ 1.1 · V'⁴ M.

So V⁴/M is the same for every galaxy to within 10%. This second bound needs no knowledge of G or a₀. Either bound fails if a single galaxy falls outside it, and the dark matter allowed by the hypothesis is already counted.

## How it follows from the hypothesis
1. **Limits from `flat`.** The limits M and V are those given by `flat`, because limits are unique. So M > 0 and V > 0. Eventually r > 0, M_b(r) > M/2 and v(r) > 0.
2. **The Newtonian acceleration goes to 0⁺.** Let S(r) = M_b(r) + M_d(r). The 10% dark-matter clause gives S ≤ 1.1·M_b. So 0 ≤ x(r) = G S(r)/r² ≤ 1.1·G·M_b(r)·r⁻², which goes to 0 by the squeeze theorem. Also S ≥ M_b > 0 eventually, so x(r) tends to 0 from above.
3. **Applying the deep-MOND clause.** Compose the deep-MOND limit law(x)/√(a₀x) → 1 with x(r). Then use `orbit`, which says law(x(r)) = v²/r, together with √(a₀ G S/r²) = √(a₀ G S)/r. Together these give v(r)²/√(a₀ G S(r)) → 1.
4. **Inverting.** a₀ G S(r) = (v²/(v²/√(a₀GS)))² eventually, and this tends to (V²/1)² = V⁴.
5. **Using M_b ≤ S ≤ 1.1·M_b.** Pass to the limit on both sides: a₀ G M ≤ V⁴ ≤ 1.1·a₀ G M.
6. **Plugging in the window 1.0e-10 ≤ a₀ ≤ 1.5e-10** gives the absolute bounds.
7. **Comparing two galaxies.** All galaxies share one a₀. So V⁴M' ≤ 1.1·a₀GM·M' ≤ 1.1·M·V'⁴.

## Why the hypothesis is needed
In the Newtonian world `wNewt` (law = id, with a dark halo that grows with radius), every galaxy has M = 1 and V = √G. So V⁴/(GM) = G ≈ 6.67×10⁻¹¹ m/s², which is below the lower bound, and `Result` fails.

The 10% dark-matter clause on its own does not give the result. Turning a flat curve into a fixed V⁴ ∝ M needs the deep-MOND limit law(x) ~ √(a₀x). The numerical window for a₀ then fixes the zero point.

```lean
/-- Baryonic Tully-Fisher zero point and scatter: for galaxies with asymptotic baryonic masses
`M, M'` and asymptotic speeds `V, V'`, `V⁴/(G M)` lies in `[1.0e-10, 1.65e-10]` m/s², and the
ratio `V⁴/M` agrees between any two galaxies to within 10%. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, ∀ M V M' V' : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    Filter.Tendsto (w.Mb j) Filter.atTop (nhds M') →
    Filter.Tendsto (w.v j) Filter.atTop (nhds V') →
    ((1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M) ∧
    V ^ 4 * M' ≤ 11 / 10 * (V' ^ 4 * M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Match.** The English claim matches `Result`.
- **Zero point:** 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M is exactly the first conjunct. Its upper end is 1.1 × 1.5e-10.
- **Scatter:** V⁴M′ ≤ 1.1·V′⁴M for every ordered pair is the second conjunct. Since it holds both ways round, V⁴/M agrees between any two galaxies to within a factor of 1.1, which is what "within 10%" means here.
- **Which limits:** `Result` quantifies over any limits M and V, but limits are unique, so these are the ones `flat` provides. The English says this too.
- **Nothing extra:** The "why the hypothesis is needed" part refers only to the `wNewt` counterexample. In that world V⁴/(GM) = G ≈ 6.67e-11, below the lower bound, so `Result` fails. That is consistent.

**From the wild part.** `Result` depends on the central MOND claims, not on decoration. Two clauses do the work:
- the deep-MOND limit, law(x) ~ √(a₀x) as x → 0⁺, which is what turns a flat curve into V⁴ ∝ M;
- the near-absence of dark matter, which puts M_b in place of the total enclosed mass.

The modelling assumptions alone (`orbit`, `flat`) don't give it, as `wNewt` shows. The 10% dark-matter allowance only widens the upper bound to 1.1·a₀. My objections as hostile referee:
- **It's short.** This is the textbook derivation from Milgrom's law, a few lines from the hypothesis, so it is close to a direct consequence of the deep-MOND limit plus circular orbits.
- **Some of it is put in by hand.** The numbers 1.0e-10, 1.65e-10 and 10% come straight from the window chosen for a₀ and the 10% dark-matter cap, not from anything learned.
- **Hidden assumption:** a single law and a single a₀ shared by every galaxy is built into `World`, and that is the real source of the "no scatter" part.

Even so, it is a genuine consequence of the wild part, not a restatement of it.

**Novelty.** This is MOND's best-known prediction. Milgrom derived V⁴ = G·M·a₀, with zero intrinsic scatter, in 1983, and McGaugh et al. confirmed it observationally in 2000. Nothing here is new.

**Verdict.** This is a correct formalisation of a classic, well-known derivation. It's worth keeping as a sanity check or teaching benchmark, but it is not a new result.

Search: "MOND prediction baryonic Tully-Fisher relation V^4 = G M a0 Milgrom 1983 McGaugh". Sources:
- [arXiv astro-ph/0003001](https://arxiv.org/abs/astro-ph/0003001): McGaugh et al., the baryonic Tully-Fisher relation
- [arXiv 0806.2585](https://arxiv.org/pdf/0806.2585): the deep-MOND derivation of V⁴ = GMa₀
- [arXiv 1107.2934](https://arxiv.org/pdf/1107.2934): MOND predicts no intrinsic scatter and a zero point set by a₀
- [arXiv 2501.17006](https://arxiv.org/pdf/2501.17006): MOND review; observed intrinsic scatter about 6%
- [ar5iv 2004.14402](https://ar5iv.labs.arxiv.org/html/2004.14402)
- [arXiv 0901.4935](https://arxiv.org/pdf/0901.4935)
