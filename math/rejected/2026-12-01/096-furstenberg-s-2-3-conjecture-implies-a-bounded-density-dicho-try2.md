# Furstenberg's ×2,×3 conjecture implies a bounded-density dichotomy for every pair ×2^a, ×3^b

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [096-furstenberg-s-2-3-conjecture-implies-a-bounded-density-dicho-try2.lean](096-furstenberg-s-2-3-conjecture-implies-a-bounded-density-dicho-try2.lean)

## Result
Fix integers a, b ≥ 1 and a Borel probability measure μ on the circle ℝ/ℤ. Assume μ is invariant under x ↦ 2^a x and under x ↦ 3^b x, and that μ is ergodic for these two maps taken together. Then one of the following holds:
- μ is supported on a finite set, or
- μ is absolutely continuous with density at most a·b, meaning μ(E) ≤ a·b·Leb(E) for every Borel set E.

So for ×4 and ×9, for ×8 and ×3, or for any other pair of powers of 2 and 3, no fractal or singular continuous measure is both invariant and jointly ergodic. A ×4,×9-ergodic measure does not have to be ×2,×3-invariant, so the hypothesis cannot be applied to μ directly.

## How it follows from the hypothesis
1. Multiplication by m·n is ×m followed by ×n, so the preimage of s under ×mn is ×m⁻¹(×n⁻¹ s). If s is invariant under ×m, it is also invariant under every ×m^i (`timesN_mul`, `timesN_mul_preimage`, `preimage_pow_eq`).
2. Average μ over a finite family of pushforwards. Let S = Σ_{i<a, j<b} (×2^i 3^j)_* μ and ν = (ab)⁻¹ S. Since S(circle) = ab, ν is a probability measure (`sum_meas_apply`, `avgSum_apply`).
3. ν is ×2-invariant. Pulling back by ×2 moves the index i to i+1. Because μ is ×2^a-invariant, the term i = a equals the term i = 0, so the shifted sum equals the original (`sum_range_shift`). The same argument in j, using ×3^b-invariance, shows ν is ×3-invariant.
4. ν is jointly ×2,×3-ergodic. Let s be invariant under ×2 and ×3. Then s is invariant under every ×2^i 3^j, so ν(s) = μ(s) and ν(sᶜ) = μ(sᶜ). The set s is also invariant under ×2^a and ×3^b, so ergodicity of μ gives μ(s) = 0 or μ(sᶜ) = 0.
5. Apply the hypothesis to ν: either ν is Lebesgue measure or ν is carried by a finite set F.
6. The (0,0) term of S is μ itself, so μ ≤ S = ab·ν. If ν is Lebesgue, then μ ≤ ab·Leb. If ν(Fᶜ) = 0, then μ(Fᶜ) ≤ ab·ν(Fᶜ) = 0.

## Why the hypothesis is needed
Step 5 is the only place where singular non-atomic measures are ruled out, and it uses the ×2,×3 rigidity statement on the averaged measure ν. Rudolph's entropy theorem does not exclude a zero-entropy, positive-dimensional ×4,×9-ergodic measure, and neither does Furstenberg's theorem on closed invariant sets. Steps 2 to 4 convert ×2^a, ×3^b data into ×2, ×3 data while keeping ergodicity. Without the conjecture, nothing forces ν, and so nothing forces μ, to be absolutely continuous.

```lean
open MeasureTheory

/-- For every pair of powers `2^a, 3^b` (a, b ≥ 1): a probability measure on the circle that
is invariant and jointly ergodic under `×2^a` and `×3^b` either is absolutely continuous with
density at most `a*b`, or is supported on a finite set. -/
def Result : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
      MeasurePreserving (timesN (2 ^ a)) μ μ →
      MeasurePreserving (timesN (3 ^ b)) μ μ →
      (∀ s : Set UnitAddCircle, MeasurableSet s →
        timesN (2 ^ a) ⁻¹' s = s → timesN (3 ^ b) ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0) →
      (μ ≤ ((a * b : ℕ) : ENNReal) • volume ∨
        ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches the Lean Result. Both say: for all a, b ≥ 1, a probability measure that is invariant and jointly ergodic under ×2^a and ×3^b either satisfies μ ≤ ab·Leb or is carried by a finite set. "Density at most a·b" is explained as μ(E) ≤ ab·Leb(E), which is exactly what the Lean says. The examples (×4,×9 and ×8,×3) are correct instances. Nothing extra is claimed.
- **From the wild part: NO, because Result is a weakened restatement of the Hypothesis.**
  - Setting a = b = 1 gives back the Hypothesis exactly. μ ≤ Leb with both measures probability measures forces μ = Leb. So Result implies Hypothesis, and the claimed proof shows Hypothesis implies Result. The two are logically equivalent. The only new content is the extension to powers.
  - The extension to powers uses a standard trick: average μ over its finitely many pushforwards to get a ×2,×3-invariant measure. Reducing ×p^m q^n pairs to ×p,×q is folklore. Tal's survey, for example, extends Rudolph's theorem to pairs p^{m₁}q^{n₁}, p^{m₂}q^{n₂} through the invertible extension. The Result is not a new consequence of the conjecture. It is the conjecture for powers of 2 and 3, which experts already treat as the same problem.
  - The bound ab is not sharp. Under the hypothesis, ν = Leb, so μ ≪ Leb. Lebesgue measure is ergodic under ×2^a alone, so any ×2^a-invariant probability measure absolutely continuous with respect to Leb must equal Leb. So the honest conclusion is μ = Leb. The "density ≤ ab" form is weaker than what the argument actually gives, which makes it look like a new quantitative result when it isn't.
  - The truth of the Result does rely on the open conjecture; it isn't known unconditionally. But it is an equivalent form of the hypothesis, which the rules mark NO.
- **Novelty.** I searched "Furstenberg ×2 ×3 conjecture equivalent for powers ×p^a ×q^b invariant measure averaging reduction". I didn't find a paper stating this exact averaging argument. Still, reducing power pairs to the base case is standard: Tal's survey (§ on Rudolph's theorem) does it for exponent pairs with nonzero determinant. The conjecture is also routinely stated for any pair of multiplicatively independent integers (arXiv 2410.22701). A trivially equivalent rephrasing like this counts as KNOWN.
- **Verdict:** not worth keeping. It is the conjecture itself, slightly weakened and lightly generalized.

Sources:
- [Tal, Furstenberg's Times 2, Times 3 Conjecture (a Short Survey)](https://arxiv.org/html/2110.05989v16)
- [arXiv PDF 2110.05989](https://arxiv.org/pdf/2110.05989)
- [Formulations of Furstenberg's ×2×3 conjecture in complex analysis and operator algebras](https://arxiv.org/pdf/2410.22701)
