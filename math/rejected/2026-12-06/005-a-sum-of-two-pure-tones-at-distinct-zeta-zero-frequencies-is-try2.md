# A sum of two pure tones at distinct zeta-zero frequencies is never periodic

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [005-a-sum-of-two-pure-tones-at-distinct-zeta-zero-frequencies-is-try2.lean](005-a-sum-of-two-pure-tones-at-distinct-zeta-zero-frequencies-is-try2.lean)

## Result
Take two distinct positive ordinates γ₁ ≠ γ₂ of nontrivial zeros of ζ. Take any nonzero real amplitudes a, b and any real phases φ, ψ. Then the signal

f(t) = a·cos(γ₁ t + φ) + b·cos(γ₂ t + ψ)

has no nonzero period. If f(t + T) = f(t) for every real t, then T = 0. In the explicit formula, each zero contributes an oscillation of the form cos(γ log x + φ). So this says that no two of those oscillations combine into a periodic pattern, whatever amplitudes and phases they have.

## How it follows from the hypothesis
1. **Integer relations are ruled out.** Linear independence restricts to the pair {γ₁, γ₂} through the injective map Fin 2 → ordinates. So for integers m, n, the equation m·γ₁ = n·γ₂ forces m = n = 0.
2. **Shift differences.** Let D_γ(t) = a·cos(γ(t+T)+φ) − a·cos(γt+φ). Periodicity of f says D_{γ₁}(t) + D_{γ₂}(t) = 0 for all t.
3. **Addition formula.** The cosine addition formulas give D_γ(t+s) + D_γ(t−s) = 2cos(γs)·D_γ(t).
4. **Separating the two tones.** Combining steps 2 and 3 at t+s, t−s and t gives (cos(γ₁s) − cos(γ₂s))·D_{γ₁}(t) = 0 for all s and t.
5. **A good s exists.** Suppose cos(γ₁s) = cos(γ₂s) for every s. Then s = 2π/γ₁ gives cos(2πγ₂/γ₁) = 1. That makes γ₂ = kγ₁ for some integer k, which step 1 rules out. So some s₀ has cos(γ₁s₀) ≠ cos(γ₂s₀).
6. **Each tone is periodic.** By steps 4 and 5, D_{γ₁} ≡ 0, and then D_{γ₂} ≡ 0 by step 2. Evaluating at t = −φ/γ and using a ≠ 0 (or b ≠ 0) gives cos(γ₁T) = 1 and cos(γ₂T) = 1.
7. **Conclusion.** So γ₁T = 2πn and γ₂T = 2πm for integers n, m. This gives m·γ₁ = n·γ₂, so m = n = 0 by step 1. Then γ₁T = 0, and since γ₁ > 0, T = 0.

## Why the hypothesis is needed
If γ₂/γ₁ = p/q were rational, then T = 2πq/γ₁ would be a nonzero period of every such f. So the Result says exactly that no two ordinates have a rational ratio. That property of the actual zeros of ζ is open and does not follow from anything about ζ that Mathlib knows. Nothing in the argument uses where the zeros are. Their arithmetic independence is the only input, and it enters through step 1. The rest of the argument turns that algebraic fact into a statement about signals that holds for all amplitudes and phases.

```lean
/-- No superposition of two pure tones at distinct zeta-zero frequencies, with any nonzero
amplitudes and any phases, has a nonzero period. -/
def Result : Prop :=
  ∀ γ₁ ∈ zetaZeroOrdinates, ∀ γ₂ ∈ zetaZeroOrdinates, γ₁ ≠ γ₂ →
    ∀ a b φ ψ : ℝ, a ≠ 0 → b ≠ 0 → ∀ T : ℝ,
      (∀ t : ℝ, a * Real.cos (γ₁ * (t + T) + φ) + b * Real.cos (γ₂ * (t + T) + ψ)
          = a * Real.cos (γ₁ * t + φ) + b * Real.cos (γ₂ * t + ψ)) →
      T = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean statement. Lean requires that for distinct ordinates γ₁ ≠ γ₂, nonzero amplitudes a, b, any phases φ, ψ and any T, if f(t+T) = f(t) for every t then T = 0. That is exactly "f has no nonzero period". The extra material about the explicit formula is motivation only and adds no claim.
- **From the wild part:** No. The write-up itself shows the Result is equivalent to "no two distinct ordinates have a rational ratio" (γ₁/γ₂ ∉ ℚ).
  - That is the hypothesis applied only to pairs, i.e. two-element subsets: a strict special case of linear independence.
  - The signal framing is a classical fact: a sum of two sinusoids is periodic exactly when the frequency ratio is rational. It is decoration.
  - What's left is "LI implies no rational relation between two ordinates", which is immediate from the definition. This is the "special case / restatement" situation, so NO.
  - Pairwise irrationality is itself open, but the Result only rephrases a weak piece of the hypothesis. It is not a real consequence of it.
  - It also tells us nothing about the Mertens function or the oscillations that Ingham's work concerns. That needs independence over arbitrarily many ordinates at once, not just pairs.
- **Novelty:** The search found no paper stating this particular two-tone result, which is expected for something this trivial. The underlying implication (LI rules out rational ratios of ordinates) is standard folklore, and LI is a staple of the papers below. A sum of cosines being periodic iff the frequency ratio is rational is textbook material. I'm marking it KNOWN as a folklore consequence, not as a specific citation.
- **Searches:** "ratio of two Riemann zeta zero ordinates irrational linear independence conjecture". Sources:
  - [Linear relations of zeroes of the zeta-function (arXiv:1209.3843)](https://arxiv.org/pdf/1209.3843)
  - [ar5iv version of 1209.3843](https://ar5iv.labs.arxiv.org/html/1209.3843)
  - [An effective Linear Independence conjecture… (arXiv:2311.04860)](https://arxiv.org/pdf/2311.04860)
  - [Shifting the ordinates of zeros of ζ (arXiv:2405.11084)](https://arxiv.org/pdf/2405.11084)
  - [Large sieve, monodromy… independence of the zeros (arXiv:0807.2118)](https://arxiv.org/pdf/0807.2118)
- **Verdict:** Not worth keeping.
