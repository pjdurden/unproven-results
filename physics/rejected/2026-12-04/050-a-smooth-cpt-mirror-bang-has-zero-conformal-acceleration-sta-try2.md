# A smooth CPT-mirror Bang has zero conformal acceleration, stationary entropy and stationary self-conjugate densities

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [050-a-smooth-cpt-mirror-bang-has-zero-conformal-acceleration-sta-try2.lean](050-a-smooth-cpt-mirror-bang-has-zero-conformal-acceleration-sta-try2.lean)

## Result
Take any universe that is the CPT mirror of itself across the Bang.
1. If the conformal-time scale factor a(τ) is twice differentiable, then a''(0) = 0. The Bang has zero conformal acceleration.
2. If the total entropy is differentiable, then S'(0) = 0. The Bang is a stationary point of the entropy, not only its minimum.
3. If a species is its own antiparticle (conj s = s, for example a Majorana neutrino or a photon-like species) and its number density is differentiable, then the density does not change at the Bang.

Here is why clause 1 matters physically. In conformal time the second Friedmann equation reads a'' = (4πG/3)(ρ − 3p)a³. The standard radiation plus pressureless-matter FLRW solution is a(τ) = c₁τ + c₂τ², and c₂ is proportional to the comoving matter density. Under the hypothesis, any smooth scale factor through the Bang must have c₂ = 0. The τ² term is exactly what dust contributes. So non-relativistic matter cannot affect the expansion at second order at the Bang. Near the Bang the expansion must be purely radiation-like (trace-free).

## How it follows from the hypothesis
1. (`deriv_even_of_odd`) Assume f(−x) = −f(x) and f is differentiable. Differentiate both sides at x with the chain rule. The left side gives −f'(−x) and the right side gives −f'(x). Derivatives are unique, so f'(−x) = f'(x): the derivative of an odd function is even.
2. (`deriv_odd_of_even`) Assume g(−x) = g(x) and g is differentiable. The same argument gives g'(−x) = −g'(x).
3. (`deriv_zero_of_even`) Put x = 0 in step 2. Then g'(0) = −g'(0), so g'(0) = 0.
4. Scale factor: the hypothesis makes a odd. Step 1 makes a' even. Step 3 applied to a' gives a''(0) = 0.
5. Entropy: the hypothesis makes S even, so step 3 gives S'(0) = 0.
6. Self-conjugate species: the hypothesis gives n_s(−τ) = n_{conj s}(τ) = n_s(τ). So n_s is even, and step 3 gives n_s'(0) = 0.

## Why the hypothesis is needed
Every World axiom still holds for the world `wTilt`, where a(τ) = τ + τ², with one species and constant density and entropy. Its scale factor is a polynomial, so it is twice differentiable, a(0) = 0, and a(τ) > 0 for τ > 0. But a''(0) = 2 ≠ 0. This is the radiation-plus-dust shape the result rules out. Without the mirror condition nothing stops a τ² term at the Bang.

```lean
def Result (w : World) : Prop :=
  (Differentiable ℝ w.a → Differentiable ℝ (deriv w.a) → deriv (deriv w.a) 0 = 0) ∧
  (Differentiable ℝ w.entropy → deriv w.entropy 0 = 0) ∧
  (∀ s : Fin w.n, w.conj s = s → Differentiable ℝ (w.density s) →
      deriv (w.density s) 0 = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three formal clauses match Result. Clause 1's "twice differentiable" fits the hypotheses `Differentiable a` and `Differentiable (deriv a)`. The English still claims more than Result. (a) "The Bang is a stationary point of the entropy, *not only its minimum*" says S has a minimum at 0. Result does not state that. The World only gives monotonicity on τ ≥ 0, and Result says nothing about it. (b) The physics paragraph says "c₂ = 0", "non-relativistic matter cannot affect the expansion at second order" and "expansion must be purely radiation-like (trace-free)". These rely on the Friedmann equation, which is not in the World or in Result. Result only says a''(0) = 0 for an arbitrary odd function. It does not connect this to ρ − 3p. That would also need ρ and p to stay finite with a³ → 0, which is questionable at a singularity. The headline overreaches, so the answer is NO.
- **FROM_WILD.** All three clauses are basic calculus about parity. A differentiable odd function has an even derivative. An even differentiable function has zero derivative at 0. The hypothesis is used only as "a is odd, S is even, and n_s is even when conj s = s". That is a direct restatement of its own conjuncts, followed by a textbook lemma. None of the actual physics content is used: CPT, antimatter, the reversed arrow of time, or the right-handed-neutrino dark matter. Clause 3 is only the Hypothesis density condition with conj s = s substituted in. The `wTilt` counterexample shows only that the hypothesis is needed for the conclusion. It does not show the conclusion depends on the wild part. So this is a trivial special case.
- **NOVELTY.** Boyle–Finn–Turok state the oddness condition a(−τ) = −a(τ) themselves, with a ∝ τ near the Bang "as in the radiation era". An odd analytic a has only odd powers of τ, so it has no τ² (dust) term at the Bang. That is already implicit in the source, and the radiation-dominated reading is their stated picture. Searched: "Boyle Finn Turok CPT-symmetric universe scale factor odd function conformal time a(-τ) = -a(τ) radiation dominated".
  - [arXiv:1803.08930](https://arxiv.org/abs/1803.08930v2) (companion BFT paper stating the odd scale factor with a ∝ τ near the Bang)
  - [arXiv:2109.06204](https://arxiv.org/pdf/2109.06204) (Boyle–Turok, two-sheeted analytic extension)
  - [arXiv:1909.05816](https://ar5iv.arxiv.org/html/1909.05816) (Klinkhamer–Ling on the singularity of the BFT metric)
  - [arXiv:2002.07550](https://arxiv.org/pdf/2002.07550)
- **Verdict:** not worth keeping. It is a parity lemma dressed up as cosmology.
