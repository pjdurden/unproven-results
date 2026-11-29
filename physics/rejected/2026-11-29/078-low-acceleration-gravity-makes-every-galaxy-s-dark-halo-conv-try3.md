# Low-acceleration gravity makes every galaxy's dark halo converge to a finite total mass

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [078-low-acceleration-gravity-makes-every-galaxy-s-dark-halo-conv-try3.lean](078-low-acceleration-gravity-makes-every-galaxy-s-dark-halo-conv-try3.lean)

## Result
Assume the MOND hypothesis holds. Then in every galaxy the enclosed dark mass M_d(r) has a finite limit as r → ∞, so every halo has a well-defined, finite total mass.

The proof also gives the limit: M_d(∞) = V⁴/(a₀G) − M_b(∞).

The 10% dark-matter cap is not enough on its own. It only says 0 ≤ M_d(r) ≤ M_b(r)/10. That keeps M_d bounded, but M_d could still oscillate forever, for example a halo with shells that come and go at ever larger radii. The deep-MOND law rules this out.

In Newtonian dynamics the opposite happens. A flat rotation curve forces the halo mass to grow like M_d(r) ∝ r, so it never converges.

## How it follows from the hypothesis
1. Fix galaxy i. The `flat` field gives M_b(r) → M > 0 and v(r) → V > 0.
2. Define the Newtonian acceleration x(r) = G(M_b + M_d)/r². The dark mass is non-negative and at most M_b/10, so 0 ≤ x(r) ≤ 2G·M_b(r)/r². The upper bound tends to 0, so x(r) → 0 by squeezing. Once M_b(r) > M/2, x(r) > 0. Together these give x(r) → 0⁺ (`accN_tendsto`).
3. Put x(r) into the deep-MOND clause: law(x(r))/√(a₀x(r)) → 1.
4. For large r, `orbit` gives law(x(r)) = v²/r. Also √(a₀x(r)) = S(r)/r, where S(r) = √(a₀G(M_b + M_d)). The 1/r cancels in the ratio, so S(r) = v² / [law(x)/√(a₀x)] eventually.
5. The numerator tends to V² and the denominator tends to 1, so S(r) → V².
6. Squaring and dividing by a₀G: the total enclosed mass M_b + M_d = S²/(a₀G) tends to V⁴/(a₀G).
7. Subtracting M_b(r) → M gives M_d(r) → V⁴/(a₀G) − M.

## Why the hypothesis is needed
`needs` uses the Newtonian world `wNewt` (law = id). Its rotation curve is flat and its baryonic mass is finite, and it has M_d(r) = max(r, 0), which goes to infinity. The proof assumes a limit D exists. Then for large r we would have M_d(r) < D + 1, but also r ≥ D + 2, which is a contradiction.

The non-convergence is not caused by the dark-matter cap. In step 2 the cap only keeps x(r) small, and the convergence itself comes from the √(a₀x) law in steps 3 to 6. Under Newton, v²/r = G·M_enc/r² with v → V forces M_enc ~ V²r/G. Under deep MOND, v⁴ = a₀G·M_enc forces M_enc to a constant.

```lean
/-- Every galaxy's enclosed dark mass converges as `r → ∞`: dark halos have a finite,
well-defined total mass. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∃ D : ℝ, Filter.Tendsto (w.Md i) Filter.atTop (nhds D)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** `Result` only says that for each galaxy `Md i` converges to some real D. The English claims more than that:
- It states a specific limit, M_d(∞) = V⁴/(a₀G) − M_b(∞). `Result` does not contain this; the claim is only backed by "the proof also gives".
- Its comparison with Newtonian dynamics ("a flat curve forces M_d ∝ r") and its argument that "the cap is not enough on its own" come from side lemmas (`needs`, `accN_tendsto`) that are not shown or certified here.
- The causal headline, "low-acceleration gravity makes every halo converge", is a reading of the proof, not part of the statement.

Because the English asserts more than `Result` certifies, the answer is NO.

**On FROM_WILD.** The proof does use the deep-MOND clause law(x)/√(a₀x) → 1 rather than just the 10% cap, so the hypothesis is not decorative. But the step that matters is the textbook deep-MOND / baryonic Tully–Fisher calculation:
- In deep MOND, v⁴ = a₀·G·M_enc.
- With v → V, this forces M_enc → V⁴/(a₀G).
- Subtracting M_b gives the limit of M_d.

So `Result` is a weakened special case of the asymptotic Tully–Fisher law. That law follows from the hypothesis's own deep-MOND clause in one limit computation, using the `orbit` and `flat` modelling fields. The hypothesis entry already lists it as "derived in literature".

There is also a physics problem. Inside a MOND world the "dark mass" M_d is a fudge term capped at 10%. Saying that this leftover term converges adds nothing physical beyond "the total enclosed mass converges", and that is exactly the Tully–Fisher statement. Because it is a restatement of a known consequence, the answer is NO.

**On NOVELTY.** The relation V∞⁴ = G·M·a₀, together with the resulting finite asymptotic enclosed mass, appears in Milgrom (1983) and in standard reviews. In those sources, r cancels in v²/r = √(a₀GM)/r, which leaves v⁴ = GMa₀. I found it with one search: "MOND asymptotic flat rotation velocity V^4 = G M a0 baryonic Tully-Fisher Milgrom 1983". I found nothing that makes "the dark halo converges" a new result beyond this.

**Verdict:** not worth keeping. It is a renamed corollary of the baryonic Tully–Fisher relation in deep MOND, and the English overstates the Lean statement.

Sources:
- [MOND – A Review (Famaey & McGaugh), arXiv:1405.1695](https://ar5iv.labs.arxiv.org/html/1405.1695)
- [The Baryonic Tully-Fisher Relation of Gas Rich Galaxies as a Test of ΛCDM and MOND, arXiv:1107.2934](https://arxiv.org/pdf/1107.2934)
- [MOND review, arXiv:0901.4935](https://ar5iv.labs.arxiv.org/html/0901.4935)
- [Theoretical implications of the galactic radial acceleration relation, arXiv:1802.10211](https://arxiv.org/pdf/1802.10211)
