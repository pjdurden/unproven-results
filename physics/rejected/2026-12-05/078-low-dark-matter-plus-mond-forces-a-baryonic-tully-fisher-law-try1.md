# Low dark matter plus MOND forces a baryonic Tully-Fisher law with a fixed normalization

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [078-low-dark-matter-plus-mond-forces-a-baryonic-tully-fisher-law-try1.lean](078-low-dark-matter-plus-mond-forces-a-baryonic-tully-fisher-law-try1.lean)

## Result
Take any galaxy in the world. Let M be the limit of its enclosed baryonic mass and V the asymptotic speed of its flat rotation curve. Then

  1.0e-10 · G · M ≤ V⁴ ≤ 1.65e-10 · G · M  (SI units).

So the fourth power of the flat rotation speed is set by the visible mass alone, with the same proportionality constant (up to these bounds) in every galaxy. This is a baryonic Tully-Fisher relation. The window comes from a₀ ∈ [1.0e-10, 1.5e-10] and from the dark mass being at most 10% of the baryonic mass (1.5 × 1.1 = 1.65).

## How it follows from the hypothesis
1. **Fourth-power identity (`v4_eq`).** Write x(r) = G(M_b + M_d)/r² and q(x) = law(x)/√(a₀x). At any radius where x > 0, the orbit equation gives v² = r·law(x), and law(x) = q·√(a₀x). Squaring gives v⁴ = r²·q²·a₀x = q(x)²·a₀·G·(M_b + M_d). The r² cancels exactly.
2. **x stays positive far out.** M_b(r) → M > 0, so eventually M_b > M/2. Then x(r) > 0 for large r.
3. **x(r) → 0⁺ as r → ∞.** Since M_d ≤ M_b/10 ≤ M_b, we have 0 ≤ x(r) ≤ G·2M_b(r)/r², and the right side tends to 0. By squeezing, x tends to 0 from inside (0, ∞).
4. **Deep-MOND limit applied.** Composing the hypothesis law(x)/√(a₀x) → 1 (as x → 0⁺) with step 3 gives q(x(r))² → 1 as r → ∞.
5. **Lower bound.** From step 1 and M_d ≥ 0, v⁴ ≥ q²·a₀G·M_b(r) for large r. Taking limits gives V⁴ ≥ a₀GM ≥ 1.0e-10·G·M.
6. **Upper bound.** From step 1 and the low-dark-matter clause M_d ≤ M_b/10, v⁴ ≤ q²·a₀G·(M_b + M_b/10). Taking limits gives V⁴ ≤ a₀G·(11/10)M ≤ 1.5e-10·G·(11/10)M = 1.65e-10·G·M.

## Why the hypothesis is needed
In the Newtonian world `wNewt` (law = id, with a dark halo that grows linearly with r), the rotation curve is also flat. But V⁴ = G² there, which has nothing to do with the baryonic mass M = 1. Since G = 6.674e-11 < 1.0e-10, we get G² < 1.0e-10·G·M, so the lower bound fails. Two ingredients do the work: the deep-MOND limit ties V⁴ to the enclosed mass with the universal constant a₀, and the low-dark-matter clause stops that enclosed mass from growing past the baryons.

```lean
/-- Baryonic Tully-Fisher law with fixed normalization: for every galaxy, the fourth power
of the asymptotic flat rotation speed lies between `1.0e-10 · G · M` and `1.65e-10 · G · M`,
where `M` is the total baryonic mass. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ M V : ℝ,
    Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
    Filter.Tendsto (w.v i) Filter.atTop (nhds V) →
    (1.0e-10 : ℝ) * w.G * M ≤ V ^ 4 ∧ V ^ 4 ≤ (1.65e-10 : ℝ) * w.G * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim says the same thing as `Result`: for every galaxy, if the baryonic mass tends to M and the speed tends to V, then 1.0e-10·G·M ≤ V⁴ ≤ 1.65e-10·G·M. Two small points. First, the line "same proportionality constant in every galaxy" is too strong. `Result` only gives a window, and the actual constant a₀·(1 + M_d/M_b) can be different in each galaxy anywhere within a 10% band, because the dark-matter fraction is set galaxy by galaxy. The English does say "up to these bounds", so I'm counting it as a match. Second, `Result` does not require M > 0 itself, but `flat` supplies that, so this is harmless.
- **FROM_WILD:** The result really does depend on the wild part. The proof uses two clauses: the deep-MOND limit law(x)/√(a₀x) → 1 as x → 0⁺, and the dark-matter cap M_d ≤ M_b/10. Neither comes from the modelling assumptions (`orbit`, `flat`). The counterexample `wNewt` shows this: it has flat curves under Newtonian dynamics with a growing halo, and the lower bound fails there. Two hypothesis clauses are never used: law x ≥ x and law x / x → 1 as x → ∞. They are decorative but do no harm.
  - **Hostile caveat:** once you have flat curves and finite baryonic mass, the deep-MOND clause is very close to being the baryonic Tully-Fisher relation. The proof is just the r² cancellation plus taking limits. The hypothesis block's own "If true" line already lists this as "derived in literature". This is borderline on the "restatement" criterion, but it is a derivation and not literally the hypothesis restated, so YES.
- **NOVELTY:** This is the textbook consequence of MOND. Milgrom predicted V⁴ = G·M·a₀ in 1983, with zero intrinsic scatter and a normalization set by a₀. The only additions here are the numerical window and the 10% dark-matter slack, which is just bookkeeping. Search: "MOND deep limit implies baryonic Tully-Fisher relation V^4 = G M a0 Milgrom".
- **VERDICT:** Formally sound and correctly tied to the hypothesis, but there is nothing new in it. It's a correct Lean formalization of a classic derivation, not a new result. Not worth keeping as a finding. Keep it only as a sanity check that the formalization works.

Sources:
- [arXiv:1107.2934 – BTFR of gas-rich galaxies as a test of ΛCDM and MOND](https://arxiv.org/pdf/1107.2934)
- [arXiv:1912.00716 – Dark matter vs. modified dynamics: reaction vs. prediction](https://arxiv.org/pdf/1912.00716)
- [arXiv:2501.17006 – Modified Newtonian Dynamics (MOND) review](https://arxiv.org/pdf/2501.17006)
- [arXiv:2210.06082](https://arxiv.org/pdf/2210.06082)
- [arXiv:2307.10228](https://web3.arxiv.org/pdf/2307.10228)
