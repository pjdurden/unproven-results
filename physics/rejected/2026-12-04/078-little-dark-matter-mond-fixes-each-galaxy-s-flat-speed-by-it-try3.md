# Little-dark-matter MOND fixes each galaxy's flat speed by its baryonic mass, inside a numerical window, and caps its dark mass at a finite limit

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [078-little-dark-matter-mond-fixes-each-galaxy-s-flat-speed-by-it-try3.lean](078-little-dark-matter-mond-fixes-each-galaxy-s-flat-speed-by-it-try3.lean)

## Result
Take any galaxy whose enclosed baryonic mass tends to M > 0 and whose rotation speed tends to V. Then:

1. Its enclosed dark mass converges to a finite limit D with 0 ≤ D ≤ M/10.
2. The flat speed satisfies 1.0e-10 · G(M+D) ≤ V⁴ ≤ 1.5e-10 · G(M+D), in SI units.

Together these give 1.0e-10 ≤ V⁴/(G M) ≤ 1.65e-10 m/s². The prediction uses only observables. A galaxy's measured asymptotic speed and baryonic mass test it directly, with no free halo parameter. Under Newtonian dynamics a flat curve needs a dark mass that grows without bound. Here the dark component cannot keep growing and must settle to a finite total.

## How it follows from the hypothesis
1. Since Mb → M > 0, the enclosed baryonic mass eventually lies between M/2 and M+1. The 10% cap gives Md ≤ Mb/10. So the total enclosed mass T(r) = Mb + Md is eventually positive and at most 1.1(M+1).
2. The Newtonian acceleration x(r) = G T(r)/r² is therefore eventually positive. It lies between 0 and 1.1 G(M+1)/r², so x(r) → 0 from above.
3. Composing this with the deep-MOND clause gives law(x(r)) / √(a₀ x(r)) → 1.
4. By `orbit`, law(x(r)) = v²/r. Also √(a₀ x(r)) = √(a₀ G T(r)) / r. Because law x ≥ x > 0, we get v² > 0 (so v ≠ 0), and the ratio in step 3 equals v² / √(a₀ G T(r)).
5. Since v² → V² and the ratio tends to 1, √(a₀ G T(r)) → V². Squaring gives a₀ G T(r) → V⁴, so T(r) → V⁴/(a₀G).
6. Subtracting Mb → M gives Md → D := V⁴/(a₀G) − M. D ≥ 0 because Md ≥ 0, and D ≤ M/10 because the 10% cap passes to the limit.
7. So V⁴ = a₀ · G(M+D), and the window 1.0e-10 ≤ a₀ ≤ 1.5e-10 gives both bounds.

## Why the hypothesis is needed
In the Newtonian world `wNewt` (law = id), the flat curve with V = √G and M = 1 comes from a dark mass Md(r) = r that grows without limit. If `Result` held there, it would need V⁴ = G² ≥ 1.0e-10 · G(1+D) with D ≥ 0. That forces G ≥ 1.0e-10, but G = 6.674e-11, so `Result` fails. The proof uses three parts of the hypothesis:
- the deep-MOND limit (steps 3 to 5);
- the boost law x ≥ x (step 4);
- the 10% dark-matter cap (steps 1 and 6).

The numerical window on a₀ gives step 7.

```lean
/-- For every galaxy with asymptotic baryonic mass `M > 0` and asymptotic rotation speed `V`:
its dark mass converges to a finite `D` with `0 ≤ D ≤ M/10`, and
`1.0e-10 · G(M+D) ≤ V⁴ ≤ 1.5e-10 · G(M+D)` (a numerically pinned speed-mass law). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) → 0 < M →
    ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ M / 10 ∧
      (1.0e-10 : ℝ) * (w.G * (M + D)) ≤ V ^ 4 ∧
      V ^ 4 ≤ (1.5e-10 : ℝ) * (w.G * (M + D))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**MATCH.** Clauses 1 and 2 of the English say exactly what `Result` says: Md converges to D, 0 ≤ D ≤ M/10, and 1.0e-10·G(M+D) ≤ V⁴ ≤ 1.5e-10·G(M+D). The extra line "1.0e-10 ≤ V⁴/(GM) ≤ 1.65e-10" follows directly from those bounds, because D ≥ 0 and M+D ≤ 1.1M. So it adds nothing new. Some framing goes slightly further than the formula:
- The title says MOND "fixes" the flat speed by baryonic mass, but `Result` only gives a window. The window is a factor of about 1.65 wide, and it comes straight from the a₀ range that the Hypothesis assumes.
- "No free halo parameter" is loose, since D still appears in the bounds.
- The line about the Newtonian case needing a dark mass that grows without bound is commentary on wNewt, not part of `Result`.

None of these claims more than the formal statement, so I accept the match.

**FROM_WILD.** The key step is the deep-MOND limit, law(x)/√(a₀x) → 1 as x → 0⁺. Combined with `orbit` and `flat`, it gives v² ≈ √(a₀GT), so V⁴ = a₀G·T(∞). That limit is the speculative part of the hypothesis. The modelling assumptions alone (`orbit`, `flat`, monotone `law`) do not give the result: wNewt shows that. The 10% dark-matter cap is also the wild "little dark matter" clause, and it is used for real: it keeps x(r) → 0 and bounds D. So the result does rest on the wild part. Still, as a hostile referee I note how short the derivation is. It is the standard two-line deep-MOND argument written out with limits.

**NOVELTY.** This is the baryonic Tully–Fisher relation, V⁴ = G·M_b·a₀, which Milgrom himself derived in 1983 as the central prediction of MOND. In the literature it is exact, with no intrinsic scatter. That the dark mass converges and is bounded by 10% is just the Hypothesis's own cap carried to the limit. Putting a₀ in [1.0, 1.5]e-10 is an input, not a prediction. The Hypothesis entry itself marks the consequence as "[derived in literature]".

**Verdict:** the formalization is correct but it reproduces textbook MOND. It is not worth keeping as a new result.

Search used: "MOND baryonic Tully-Fisher relation V^4 = G M a0 Milgrom 1983 prediction". I did not find the 1983 paper itself; the attribution to Milgrom rests on the secondary sources below.

Sources:
- [Famaey & McGaugh, MOND review (arXiv:1405.1695)](https://ar5iv.labs.arxiv.org/html/1405.1695)
- [McGaugh, BTFR of gas-rich galaxies as a test of ΛCDM and MOND (arXiv:1107.2934)](https://arxiv.org/pdf/1107.2934)
- [Milgrom, implications of the McGaugh–Lelli–Schombert RAR (arXiv:1802.10211)](https://arxiv.org/pdf/1802.10211)
- [arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
- [Mining SPARC: hidden variables in the BTFR (arXiv:2101.01537)](https://arxiv.org/pdf/2101.01537)
