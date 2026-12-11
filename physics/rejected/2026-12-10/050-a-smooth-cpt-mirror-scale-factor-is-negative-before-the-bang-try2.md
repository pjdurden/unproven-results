# A smooth CPT-mirror scale factor is negative before the Bang and has only odd powers of τ at it

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [050-a-smooth-cpt-mirror-scale-factor-is-negative-before-the-bang-try2.lean](050-a-smooth-cpt-mirror-scale-factor-is-negative-before-the-bang-try2.lean)

## Result
Take any world that satisfies the hypothesis.

1. The conformal-time scale factor is strictly negative at every time before the Bang.
2. Suppose the scale factor is smooth, meaning every iterated derivative is differentiable. Then every even-order derivative is zero at the Bang: a(0) = a''(0) = a''''(0) = ... = 0. So the Taylor expansion of a about the Bang has only odd powers: a(τ) = a₁τ + a₃τ³ + a₅τ⁵ + ...

Physical reading (not part of the Lean statement): in conformal time the Friedmann acceleration equation is a'' ∝ (ρ − 3p)a³. Radiation has ρ = 3p, so the a''(0) term measures the comoving density of pressureless matter at the Bang. The flat radiation-plus-dust solution a(τ) = Aτ + Bτ² with B > 0 has a smooth scale factor, but it is not a CPT mirror. The result rules out its τ² term and every higher even-order term.

## How it follows from the hypothesis
1. **Sign before the Bang.** Take τ < 0. The odd-scale-factor clause at −τ gives a(τ) = −a(−τ). Since −τ > 0, the modelling assumption `a_pos` gives a(−τ) > 0. So a(τ) < 0.
2. **Parity carries through derivatives (`iter_parity`).** Let f be odd and smooth. Then for every m and x, f⁽ᵐ⁾(−x) = (−1)^(m+1) f⁽ᵐ⁾(x). The proof is by induction on m.
   - Base case: this is the oddness of f.
   - Step: write g = f⁽ᵐ⁾ and s = (−1)^(m+1). The induction hypothesis says the function y ↦ g(−y) equals y ↦ s·g(y).
   - By the chain rule, the derivative of y ↦ g(−y) at −x is g'(x)·(−1).
   - By the constant-multiple rule, the derivative of y ↦ s·g(y) at −x is s·g'(−x).
   - Derivatives are unique, so s·g'(−x) = −g'(x).
   - Since s² = 1, this gives g'(−x) = (−1)^(m+2) g'(x).
3. **Even orders vanish at the Bang.** Apply step 2 with m = 2k and x = 0. Since (−1)^(2k+1) = −1, this gives a⁽²ᵏ⁾(0) = −a⁽²ᵏ⁾(0), so a⁽²ᵏ⁾(0) = 0.

## Why the hypothesis is needed
The World structure only fixes a(0) = 0 and a > 0 after the Bang. Before the Bang the scale factor is free, and nothing links its Taylor coefficients. The world `wSq` has a(τ) = τ². It is smooth, vanishes at the Bang and is positive after it. Both parts of the Result fail there: a(−1) = 1 > 0, and a''(0) = 2 ≠ 0. The bouncing world a = |τ| also fails part 1. What forces the sign flip and removes every even Taylor coefficient is the CPT reflection through the Bang, meaning the odd-scale-factor clause together with positivity after the Bang.

```lean
/-- Consequences of a CPT-mirror Bang for the conformal-time scale factor:
it is negative before the Bang, and if smooth, all its even-order derivatives
vanish at the Bang (only odd powers of τ appear in its expansion). -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, τ < 0 → w.a τ < 0) ∧
  ((∀ m : ℕ, Differentiable ℝ (iteratedDeriv m w.a)) →
    ∀ k : ℕ, iteratedDeriv (2 * k) w.a 0 = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Part 1 and the derivative-vanishing statement in part 2 match the Lean `Result`. The English overclaims in two places:
  - It says "so the Taylor expansion has only odd powers: a(τ) = a₁τ + a₃τ³ + …". Lean only proves a⁽²ᵏ⁾(0) = 0 for a C^∞ function. It does not prove the Taylor series converges or equals `a`, and a smooth function need not be analytic. The written equality claims more than the theorem.
  - The "physical reading" says the result "rules out" the dust τ² term. That is a physics gloss on the hypothesis, not something `Result` proves.
- **FROM_WILD.** The `Result` comes from the clause `a(−τ) = −a(τ)` plus the modelling assumption `a_pos`, and nothing else. The density and entropy clauses, which carry the "antimatter universe" and "arrow of time" content, go unused.
  - Part 1 is a one-line rewrite: an odd function that is positive for τ > 0 is negative for τ < 0.
  - Part 2 is a textbook fact: every even-order derivative of a smooth odd function vanishes at 0.
  - So the hypothesis is used only through its oddness clause, and the conclusion is standard real analysis. It is essentially a restatement of the hypothesis, and the wild CPT/antimatter content does no work.
- **NOVELTY.** Boyle, Finn and Turok state the oddness directly in arXiv:1803.08930 (PRL 121, 251301). The CPT condition "implies that the scale factor is odd, a(−τ) = −a(τ), with a ∝ τ near the bang". They also use it to rule out bounces with a_min > 0, which is the same point the `wBounce` counterexample makes. Boyle and Turok's 2021 paper adds a two-sheeted picture: a > 0 on one sheet and a < 0 on the other, which covers part 1. That all even derivatives vanish is an elementary corollary.
- Searched: "Boyle Turok CPT-symmetric universe scale factor odd function conformal time a(-τ) = -a(τ)".

Sources:
- [arXiv:1803.08930 (Boyle, Finn, Turok)](https://pdf.arxiv.org/pdf/1803.08930)
- [arXiv:2109.06204 (Two-Sheeted Universe, Analyticity and the Arrow of Time)](https://arxiv.org/pdf/2109.06204)
- [arXiv:2002.07550 (CPT Symmetry in Projective de Sitter Universes)](https://arxiv.org/pdf/2002.07550)
- [arXiv:1902.07584 (Comment to the CPT-symmetric Universe)](https://arxiv.org/pdf/1902.07584)
