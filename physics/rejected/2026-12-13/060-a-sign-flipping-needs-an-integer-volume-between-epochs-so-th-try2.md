# A sign-flipping Λ needs an integer volume between epochs, so the past at epoch k holds more than k Planck 4-volumes

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [060-a-sign-flipping-needs-an-integer-volume-between-epochs-so-th-try2.lean](060-a-sign-flipping-needs-an-integer-volume-between-epochs-so-th-try2.lean)

## Result
In every World where the hypothesis holds, two things are true:

1. **Integer gap.** For every pair of consecutive epochs k and k+1, some whole number n lies strictly between the two causal-past volumes: V_k < n < V_{k+1}.
2. **Epoch count is capped by volume.** For every k, the causal past at epoch k has 4-volume greater than k in Planck units: V_k > k. Equivalently, the number of epochs at which this dark energy can change sign is less than the 4-volume of the causal past, counted in spacetime atoms.

The FRW structure alone does not imply either statement. Both come from combining two parts of the claim: dark energy is the Poisson noise of a count of discrete atoms, and that noise changes sign in both directions between every pair of consecutive epochs.

## How it follows from the hypothesis
1. A set with positive probability always contains a history that obeys any property holding almost surely (`wl_mem_of_pos`). Clause (3) gives positive-probability sign-flip sets. Clause (1), required at both epochs k and k+1, holds almost surely. So there is an actual history ω that flips sign and also satisfies ρΛ_j(ω) = α(N_j(ω) − V_j)/V_j at j = k and j = k+1.
2. **Case α > 0:** use the flip from + to −. **Case α < 0:** use the flip from − to +. In both cases, dividing out the sign of α (the `wl_*_mul` lemmas) and the positive volume (`wl_div_pos`, `wl_div_neg`) gives N_k(ω) > V_k and N_{k+1}(ω) < V_{k+1}.
3. Nested causal pasts share their atoms, so N_{k+1} = N_k + ω(k+1) ≥ N_k (`cnt_succ`). The whole number n = N_k(ω) therefore satisfies V_k < n ≤ N_{k+1}(ω) < V_{k+1}. This proves part 1. In words, the dark energy can only go from above its mean to below it if the past gains volume that crosses an integer.
4. Induction (`wl_lin`): V_0 > 0. If V_k > k, the integer n with V_k < n < V_{k+1} satisfies n > k, so n ≥ k+1, and then V_{k+1} > n ≥ k+1. This proves part 2.

## Why the hypothesis is needed
The FRW part of World (positive, growing volumes with V ~ t⁴) allows any overall scale for the volumes. The counterexample World `Wsm` keeps the same times and densities but uses volumes V_k = 16^{k+1}/1024, together with the matching independent Poisson shell law. Then V_0 = 1/64 and V_1 = 1/4, so no whole number lies between them and part 1 fails. The integer constraint appears only once dark energy is tied to a count of discrete atoms that must cross its mean in both directions between consecutive epochs.

```lean
open MeasureTheory

/-- Between consecutive epochs the causal-past 4-volume crosses a whole number of Planck
volumes, and the past at epoch `k` exceeds `k` Planck 4-volumes. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, w.V k < (n : ℝ) ∧ (n : ℝ) < w.V (k + 1)) ∧
    ∀ k : ℕ, (k : ℝ) < w.V k
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** Parts 1 and 2 of the English claim match `Result` exactly. The extra sentence does not. "Equivalently, the number of epochs at which this dark energy can change sign is less than the 4-volume" is not equivalent to `∀ k, k < V k`, because `k` is just an epoch label, not a count of sign changes. It only becomes a count by reading clause (3) as "a flip is possible at every step." The headline also slips in an interpretation: "the past holds more than k Planck 4-volumes." The rule says to answer NO when in doubt, and this extra sentence overclaims, so I answer NO.
- **FROM_WILD.** The proof never uses the wild physics. Clause (2) is the actual Sorkin content: ρΛ is about 1/√V and stays comparable to ρ_M. The proof never touches it. Clause (1) only makes ρΛ an affine function of N − V, so a sign flip just becomes "the count N goes from above its mean V to below it."
  - What remains is the modeller's own assumption in clause (3): with positive probability the sign flips in both directions between *every* pair of consecutive epochs. Sorkin does not claim this; the paper only says Λ fluctuates and its sign varies over cosmic history.
  - The rest is elementary arithmetic. A nondecreasing integer count N with N_k > V_k and N_{k+1} < V_{k+1} forces an integer strictly between V_k and V_{k+1}. Induction then gives V_k > k.
  - So this is a property of the time-discretisation, specifically a ban on sub-Planck epoch spacing near V ≈ 1. It says nothing about dark energy.
  - Physically it is empty. Cosmological 4-volumes in Planck units are around 10^240, so V_k > k and the integer-gap condition hold trivially for any realistic sampling.
  - The counterexample `Wsm` only works because it uses sub-Planckian total volumes (V_0 = 1/64), a regime where the continuum FRW description, and Sorkin's model with it, does not apply anyway. The result is decorative use of the hypothesis plus a discreteness artifact.
- **NOVELTY.** I ran one search and found nothing stating this "integer volume between epochs" constraint. That is unsurprising, since it is trivial and has no physical content. The literature covers Λ of size about 1/√V, i.e. about H², and the stability of the model (arXiv:1210.2589). It does not cover per-epoch integer crossings.
- **Verdict:** don't keep it.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin 2002 (astro-ph/0209274)](https://arxiv.org/pdf/astro-ph/0209274v1.pdf)
- [Sorkin, "Is the cosmological constant a nonlocal quantum residue of discreteness…" (0710.1675)](https://www.arxiv.org/pdf/0710.1675)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [On cosmological constant in Causal Set theory (0706.0041)](https://arxiv.org/pdf/0706.0041)
- [Out of Nowhere: emergence of spacetime from causal sets (2009.02951)](https://arxiv.org/pdf/2009.02951)
