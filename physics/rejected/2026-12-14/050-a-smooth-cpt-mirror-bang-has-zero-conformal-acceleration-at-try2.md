# A smooth CPT-mirror Bang has zero conformal acceleration at the Bang, so it rules out the radiation-plus-dust expansion law

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [050-a-smooth-cpt-mirror-bang-has-zero-conformal-acceleration-at-try2.lean](050-a-smooth-cpt-mirror-bang-has-zero-conformal-acceleration-at-try2.lean)

## Result
Suppose the scale factor a(τ) is differentiable in conformal time. Then two things hold:

1. **Mirrored expansion rate.** The expansion rate is the same at mirrored times: a′(−τ) = a′(τ).
2. **No conformal acceleration at the Bang.** If a′ is also differentiable, then a″(0) = 0.

**Physical reading.** For a flat FRW universe filled with radiation and pressureless matter (dust), the Friedmann equation in conformal time has the exact solution a(τ) = Aτ + Bτ². The coefficient B is fixed by the comoving dust density ρ_m a³, so a″(0) = 2B is nonzero whenever any dust is present. A smooth CPT-mirror Bang is incompatible with that law: near the Bang, the comoving dust term in the expansion must vanish.

## How it follows from the hypothesis
1. The first clause of the hypothesis makes a odd: a(−τ) = −a(τ), so a ∘ neg = −a.
2. (Lemma `deriv_even_of_odd`) Apply the chain rule to a ∘ neg at τ. Its derivative is −a′(−τ). Differentiating −a at τ gives −a′(τ). Derivatives are unique, so a′(−τ) = a′(τ). This is part 1 of the Result.
3. (Lemma `deriv_zero_of_even`) Now take g = a′, which is even. Apply the chain rule to g ∘ neg = g at 0. This gives g′(0) = −g′(0), so g′(0) = 0.
4. Steps 2 and 3 together give a″(0) = 0.

## Why the hypothesis is needed
The World only requires a(0) = 0 and a > 0 after the Bang. The radiation-plus-dust scale factor a(τ) = τ + τ² meets both conditions and is smooth. But a′(τ) = 1 + 2τ is not even, and a″(0) = 2 ≠ 0. The proof of `needs` uses this World (`wDust`), so the Result fails without the mirror condition on the scale factor.

```lean
/-- A smooth CPT-mirror Bang: the conformal expansion rate is mirror-symmetric, and the
conformal acceleration vanishes at the Bang (no comoving dust term in a(τ) = Aτ + Bτ²). -/
def Result (w : World) : Prop :=
  Differentiable ℝ w.a →
    (∀ τ : ℝ, deriv w.a (-τ) = deriv w.a τ) ∧
    (Differentiable ℝ (deriv w.a) → deriv (deriv w.a) 0 = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says: if `a` is differentiable, then a′ is even, and a″(0) = 0 when a′ is also differentiable. The English headline goes further: "it rules out the radiation-plus-dust expansion law" and "the comoving dust term in the expansion must vanish." That reading depends on the Friedmann equation and on how B relates to ρ_m a³. Neither appears in `World`, `Hypothesis` or `Result`. The dust example is in `needs`, not in `Result`. So the English claims more than the theorem.

- **FROM_WILD.** The only part of the hypothesis used is the first clause, that a is odd. The density clause, the entropy clause and the CPT content are never touched. From that one clause, the rest is textbook calculus: the derivative of an odd function is even, and the derivative of an even function is zero at 0 (it is odd, and an odd function vanishes at the origin). Both are standard results; nothing here is cosmology. The Result is a direct consequence of one clause, just written out. That is decorative use, so the answer is NO.

  **Physics objection.** The "rules out dust" conclusion comes from the Lean encoding, not from Boyle–Finn–Turok. The 2018 paper says a(−τ) = −a(τ) with a ∝ τ near the Bang, and frames this for the radiation era. Boyle & Turok's follow-up, *Two-sheeted universe, analyticity and the arrow of time* (2109.06204), treats a(τ) as an analytic function on a two-sheeted surface, not as a globally odd real function. Under that reading the exact solution a = Aτ + Bτ² is not obviously excluded. So the "incompatibility with dust" mostly tests the formalization's choice to impose exact global oddness. It does not test the BFT proposal. A hostile referee would not accept this as a consequence of the hypothesis.

- **NOVELTY.** That a is odd with a ∝ τ near the Bang is stated in the BFT paper itself. That an odd function's derivative is even and its second derivative vanishes at the origin is standard calculus. I found no source that frames this as "a CPT-mirror Bang forbids dust." But that framing rests on the encoding problem above, so it is not a new physics result. One standard web search; I didn't read the full PDFs.

Verdict: don't keep it.

Sources:
- [Boyle, Finn, Turok – CPT-symmetric universe (1803.08930)](https://arxiv.org/pdf/1803.08930v1)
- [Boyle, Turok – Two-Sheeted Universe, Analyticity and the Arrow of Time (2109.06204)](https://arxiv.org/pdf/2109.06204)
- [CPT Symmetry in Projective de Sitter Universes (2002.07550)](https://arxiv.org/pdf/2002.07550)
- [Comment to the CPT-symmetric Universe: Two possible extensions (1902.07584)](https://arxiv.org/pdf/1902.07584)
- [Turok lecture exercises (CERN Indico)](https://indico.cern.ch/event/1378334/contributions/6055584/attachments/2941617/5168374/TurokExercises2.pdf)
