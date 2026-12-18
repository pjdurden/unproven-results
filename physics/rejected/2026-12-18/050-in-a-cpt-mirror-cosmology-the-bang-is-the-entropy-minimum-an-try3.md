# In a CPT-mirror cosmology the Bang is the entropy minimum, and every even derivative of a(τ) and odd derivative of S(τ) vanishes there

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-cosmology-the-bang-is-the-entropy-minimum-an-try3.lean](050-in-a-cpt-mirror-cosmology-the-bang-is-the-entropy-minimum-an-try3.lean)

## Result
Take any world that satisfies the CPT-mirror hypothesis. Then all four of the following hold:

1. **Scale factor.** Every even-order conformal-time derivative of the scale factor vanishes at the Bang: a(0) = a''(0) = a''''(0) = ... = 0. In particular, the acceleration a'' of the scale factor is zero at the Bang.
2. **Entropy rate.** Every odd-order derivative of the total entropy vanishes at the Bang: S'(0) = S'''(0) = ... = 0. In particular, the entropy production rate is zero at the Bang.
3. **Entropy minimum.** The Bang is a global minimum of entropy over the whole history, on both sides: S(0) ≤ S(τ) for every τ.
4. **Reversed arrow.** Before the Bang, entropy decreases as conformal time increases, so S is antitone on τ ≤ 0. Time's thermodynamic arrow therefore points away from the Bang on both sides.

The derivatives are Mathlib's `iteratedDeriv`. No smoothness is assumed, so the statement holds for every order.

## How it follows from the hypothesis
1. **Reflection lemma.** For any f : ℝ → ℝ, deriv (y ↦ f(−y)) x = −deriv f (−x).
   - If f is differentiable at −x, this is the chain rule applied with y ↦ −y.
   - If f is not differentiable at −x, then y ↦ f(−y) is not differentiable at x either, because composing it with negation gives back f. Both sides are then 0.
2. **Odd gives even.** If g is odd, then y ↦ g(−y) equals y ↦ −g(y). Differentiating both sides with step 1 shows that g' is even.
3. **Even gives odd.** If g is even, then y ↦ g(−y) equals g. Step 1 then shows that g' is odd.
4. **Scale factor parity.** The T/P part of the hypothesis makes a odd. Induction on k using steps 2 and 3 shows that the (2k)-th derivative of a is odd and the (2k+1)-th is even.
5. **Entropy parity.** The entropy-mirror part of the hypothesis makes S even. The same induction shows that the (2k)-th derivative of S is even and the (2k+1)-th is odd.
6. **Odd functions vanish at 0.** An odd function g has g(0) = −g(0), so g(0) = 0. Applying this to steps 4 and 5 gives parts 1 and 2 of the Result.
7. **Entropy minimum.**
   - For τ ≥ 0, the second law gives S(0) ≤ S(τ).
   - For τ < 0, the mirror gives S(τ) = S(−τ), and the second law on our side gives S(−τ) ≥ S(0).
8. **Reversed arrow.** Take x ≤ y ≤ 0. Then 0 ≤ −y ≤ −x, so the second law gives S(−y) ≤ S(−x). Applying the mirror to both sides turns this into S(y) ≤ S(x).

## Why the hypothesis is needed
The World only assumes the second law for τ ≥ 0 and puts no constraint on τ < 0. The world `wArrow` has S(τ) = τ. It obeys the second law, yet S(−1) = −1 < 0 = S(0), so part 3 fails.

Without the mirror, nothing makes the Bang a low-entropy point, and nothing forces the even-order structure. For example, the scale factor a(τ) = τ + τ² is a legal World with a''(0) = 2.

Each piece of the hypothesis does its own job:
- The entropy mirror pins the entropy minimum to the Bang and fixes the entropy derivatives.
- Oddness of a, which is the T/P reflection through the Bang, kills every even derivative of the scale factor.

```lean
/-- Consequences of the CPT mirror at the Bang:
* every even-order conformal-time derivative of the scale factor vanishes at τ = 0;
* every odd-order derivative of the total entropy vanishes at τ = 0;
* the Bang is a global entropy minimum over the whole history;
* before the Bang entropy decreases toward the Bang (reversed arrow of time). -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, iteratedDeriv (2 * k) w.a 0 = 0) ∧
  (∀ k : ℕ, iteratedDeriv (2 * k + 1) w.entropy 0 = 0) ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English describes the Lean `Result` accurately and adds nothing to it. The extra "why the hypothesis is needed" section is commentary, not part of the claim. Two caveats a hostile reader would raise, though neither is a mismatch:
- **The k = 0 case adds nothing.** For k = 0, the first conjunct says `iteratedDeriv 0 a 0 = a 0 = 0`. That is already the World axiom `a_bang`.
- **"Acceleration a''(0) = 0" and "entropy production rate is zero" sound stronger than they are.** Mathlib's `deriv` returns 0 wherever the function isn't differentiable. So for a non-smooth `a` or `S`, these conjuncts hold vacuously and say nothing physical. The English does admit this ("No smoothness is assumed, so the statement holds for every order"). That is a disclosure, not physics.

**2. FROM_WILD: NO.** The result does not depend on anything wild:
- **The hypothesis is just parity.** Once it is formalised as "a is odd, S is even", parts 1–2 are a textbook calculus fact: an odd function's even derivatives vanish at 0, and an even function's odd derivatives vanish at 0. Parts 3–4 are one-line consequences of "S is even" plus the second law on τ ≥ 0. You can flip that monotonicity to the other side by reflection, and get a minimum at 0.
- **None of the CPT content is used.** Not the C-conjugation density clause, nor `conj`, mass, helicity, baryon or lepton number, nor the neutrino or dark-matter labels. The only clause that actually says "antimatter universe" does no work. The hypothesis is used as an instantiated symmetry assumption, and the result is a restatement of that assumption in derivative language.
- **The entropy part was assumed, not derived.** "Entropy is mirror-symmetric" was written into the hypothesis by hand. So "the Bang is the entropy minimum" and "the arrow is reversed" are effectively assumptions coming back out.
- **The scale-factor part is already standard.** Near the Bang, Boyle–Finn–Turok's background is radiation-dominated, with a ∝ τ. Every even derivative of that vanishes trivially. So part 1 says nothing beyond the standard radiation-era FRW solution continued through τ = 0.
- **The wild prediction is never reached.** The one testable claim, a 4.8×10⁸ GeV right-handed-neutrino dark matter, appears nowhere.

**3. NOVELTY: KNOWN.** The BFT papers state explicitly that the field equation makes the scale factor odd, a(−τ) = −a(τ), with a ∝ τ near the Bang, and that continuing it gives a time-reversal isometry. Oddness, and therefore the vanishing of every even derivative, is the paper's own starting point. The later "two-sheeted universe" paper by Boyle and Turok discusses the arrow of time pointing away from the Bang on both sides. Searches run: the arXiv abstract page for 1803.08928, and "Boyle Turok CPT-symmetric universe scale factor odd function conformal time a(-τ) = -a(τ) analytic continuation".

**Verdict:** not worth keeping. It is a correct but trivial theorem about odd and even functions, wrapped in cosmological language. The physical hypothesis does none of the work, and the content is already in the source papers.

Sources:
- [arXiv:1803.08928 (Boyle, Finn, Turok, CPT-symmetric universe)](https://arxiv.org/abs/1803.08928)
- [arXiv:1803.08930 (companion paper)](https://arxiv.org/pdf/1803.08930v1)
- [arXiv:2109.06204 (Two-Sheeted Universe, Analyticity and the Arrow of Time)](https://arxiv.org/pdf/2109.06204)
- [arXiv:2002.07550 (CPT Symmetry in Projective de Sitter Universes)](https://arxiv.org/pdf/2002.07550)
- [arXiv:1902.07584 (Comment to the CPT-symmetric Universe)](https://arxiv.org/pdf/1902.07584)
