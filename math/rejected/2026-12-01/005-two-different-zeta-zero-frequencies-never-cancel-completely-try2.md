# Two different zeta-zero frequencies never cancel completely, but come arbitrarily close to it

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [005-two-different-zeta-zero-frequencies-never-cancel-completely-try2.lean](005-two-different-zeta-zero-frequencies-never-cancel-completely-try2.lean)

## Result
Take any two different positive ordinates γ₁ ≠ γ₂ of nontrivial zeros of ζ. Look at the two-frequency signal

  f(t) = cos(γ₁ t) + cos(γ₂ t),

which is the shape of the contribution these two zeros make to the explicit formula. Then:

1. **No complete cancellation:** f(t) > −2 for every real t.
2. **Cancellation is approached:** the value −2 is the infimum. For every ε > 0 there is a t with f(t) < −2 + ε.
3. **No return to full in-phase:** f(t) = 2 only at t = 0. So the signal is not periodic.

This is the two-frequency case of the Kronecker mechanism behind Ingham's oscillation theorem, proved here from scratch.

## How it follows from the hypothesis
1. **The two ordinates are independent over ℚ.** The map ![⟨γ₁⟩, ⟨γ₂⟩] from Fin 2 into the set of ordinates is injective. Composing the hypothesis with it gives `LinearIndependent ℚ ![γ₁, γ₂]`.
2. **γ₂ is never a rational multiple of γ₁.** Suppose γ₂ = q·γ₁. Then the relation q·γ₁ + (−1)·γ₂ = 0 contradicts step 1. So γ₂/γ₁ is irrational.
3. **Part 1.** Suppose f(t) ≤ −2. Since each cosine is at least −1, both cosines equal −1. Then γ₁t = (2n−1)π and γ₂t = (2m−1)π. Hence γ₂ = ((2m−1)/(2n−1))·γ₁, which step 2 forbids.
4. **Part 3.** Suppose f(t) = 2. Then both cosines equal 1, so γ₁t = 2πn and γ₂t = 2πm. If t ≠ 0 then n ≠ 0, and γ₂ = (m/n)·γ₁, which step 2 forbids.
5. **Part 2.**
   - Step 2 says γ₂/γ₁ is irrational. By Mathlib's `dense_addSubgroupClosure_pair_iff`, the group ℤ(γ₂/γ₁) + ℤ is then dense in ℝ.
   - Use continuity of cos at 0 to choose η > 0 with |x| < η ⇒ cos x > 1 − ε.
   - By density, pick integers m, n so that y = m(γ₂/γ₁) + n − (1 − γ₂/γ₁)/2 satisfies |y| < η/(2π).
   - Put t = (2m+1)π/γ₁. Then γ₁t = π + m·2π, so cos(γ₁t) = −1.
   - Also γ₂t = 2πy + π − n·2π, so cos(γ₂t) = −cos(2πy) < −(1 − ε).
   - Therefore f(t) < −2 + ε.

## Why the hypothesis is needed
- Every conclusion fails if one ordinate is an odd rational multiple of another. For example, if γ₂ = 3γ₁, then at t = π/γ₁ we get f(t) = −2, so f is periodic and both parts 1 and 3 fail.
- Mathlib knows nothing about where the zeros of ζ lie. Nothing it proves rules out two ordinates in ratio 3, or 5/3, or any odd/odd ratio. So parts 1 and 3 cannot be proved without the hypothesis.
- Part 2 depends on the hypothesis just as much, through density. If the ratio were rational, the signal would be periodic and could stay away from −2 entirely. For example, γ₂ = 2γ₁ gives f ≥ −9/8.
- The hypothesis is used in three ways: to rule out the odd/odd ratios, to rule out every rational ratio, and to drive the density argument.

```lean
def Result : Prop :=
  ∀ a b : ℝ, a ∈ zetaZeroOrdinates → b ∈ zetaZeroOrdinates → a ≠ b →
    (∀ t : ℝ, -2 < Real.cos (a * t) + Real.cos (b * t)) ∧
    (∀ ε > 0, ∃ t : ℝ, Real.cos (a * t) + Real.cos (b * t) < -2 + ε) ∧
    (∀ t : ℝ, Real.cos (a * t) + Real.cos (b * t) = 2 → t = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as Result's three parts: f > −2 everywhere, −2 is the infimum, and f = 2 only at t = 0. "So the signal is not periodic" follows from part 3, so it does not overclaim. The other remarks are framing, not extra claims: the explicit-formula reading, "from scratch", and γ₂ = 2γ₁ giving f ≥ −9/8, which is correct since 2c² + c − 1 has minimum −9/8.
- **From the wild part: no.** The proof applies the hypothesis to just two ordinates and only uses that γ₂/γ₁ is irrational. That is a special case of LI, the two-element case of pairwise independence. Full linear independence of all the ordinates is the wild content, and it is never touched. After that, the whole Result is a textbook fact: if a/b is irrational, then cos(at) + cos(bt) never reaches −2, gets arbitrarily close to it, and equals 2 only at t = 0. That is two-frequency Kronecker/Weyl density. Because Mathlib can't rule out rational ratios between zeta ordinates, the hypothesis is formally needed. But that dependence is shallow: Result is "irrational ratio ⇒ elementary trig fact", with the zeta zeros as decoration. This is exactly the case where the hypothesis is used only in an instantiated, special-case way. The Ingham/Mertens consequence that makes LI interesting needs Kronecker in infinitely many dimensions, with weights from the explicit formula, and it does not appear here.
- **Novelty.** The underlying fact is standard. Two-frequency Kronecker density for irrational ratios is classical. A closely related lemma is stated explicitly in arXiv 1502.00150, where integer independence of a and b gives sup |cos(ta) − cos(tb)| = 2 via density in 𝕋². LI ⇒ Kronecker-type simultaneous approximation is the classical mechanism in Ingham's work and in arXiv 1209.3843. Nothing new about zeta zeros comes out of this.
- **Searches:** "cos(at)+cos(bt) infimum -2 not attained irrational ratio a/b Kronecker"; "linear independence zeta zeros ordinates Ingham Mertens Kronecker…".
- **Verdict:** not worth keeping. It is a correct formalization of a trivial consequence of a small special case of LI.

Sources:
- [arXiv 1502.00150 – Bounded cosine functions (Kronecker lemma for cos(ta)−cos(tb))](https://arxiv.org/pdf/1502.00150)
- [arXiv 1209.3843 – Linear relations of zeroes of the zeta-function](https://arxiv.org/pdf/1209.3843)
- [arXiv 2311.04860 – Effective LI conjecture for zeta zeros](https://arxiv.org/pdf/2311.04860)
