# Furstenberg's ×2 ×3 conjecture gives the dichotomy for every pair (2^a, 3^b)

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [096-furstenberg-s-2-3-conjecture-gives-the-dichotomy-for-every-p-try2.lean](096-furstenberg-s-2-3-conjecture-gives-the-dichotomy-for-every-p-try2.lean)

## Result
Fix integers a, b ≥ 1. Let μ be a Borel probability measure on the circle ℝ/ℤ. Assume μ is invariant under x ↦ 2^a x and x ↦ 3^b x, and is ergodic for these two maps jointly. Then one of two things holds:
- μ is absolutely continuous, with density at most ab with respect to Lebesgue measure. That is, μ(S) ≤ ab · Leb(S) for every Borel set S.
- μ is supported on a finite set.

For example, an ergodic measure invariant under ×4 and ×9, or under ×8 and ×3, is either a bounded-density measure or a finite atomic one. So no positive-dimensional fractal measure is jointly ergodic and invariant for any such pair.

## How it follows from the hypothesis
1. Write T_n for x ↦ n x. Then T_m ∘ T_n = T_{mn}, every T_n is measurable, and if T_m⁻¹ S = S then T_{m^j}⁻¹ S = S for every j.
2. For a measure ρ, let Avg_{m,k}(ρ) = Σ_{j<k} (T_{m^j})_* ρ. Pushforward by any T_n commutes with Avg_{m,k}. If (T_{m^k})_* ρ = ρ, then (T_m)_* Avg_{m,k}(ρ) = Avg_{m,k}(ρ), because the sum is just shifted cyclically.
3. Set ν = (ab)⁻¹ · Avg_{2,a}(Avg_{3,b}(μ)). By step 2, ν is invariant under ×2 and under ×3.
4. If S is measurable and invariant under ×2 and ×3, every term of the double sum gives S the mass μ(S). So ν(S) = μ(S). Taking S to be the whole circle shows ν is a probability measure. The same holds for Sᶜ.
5. A set invariant under ×2 and ×3 is invariant under ×2^a and ×3^b (step 1). So the ergodicity of μ, together with step 4, makes ν jointly ergodic for ×2 and ×3.
6. The hypothesis now applies to ν: either ν is Lebesgue measure, or ν(Fᶜ) = 0 for some finite set F.
7. The j = 0 terms show μ(S) ≤ ab · ν(S) for every measurable S.
8. If ν is Lebesgue, step 7 gives μ(S) ≤ ab · Leb(S). If ν(Fᶜ) = 0, then μ(Fᶜ) = 0.

## Why the hypothesis is needed
The Result covers measures that are only invariant under the powers ×2^a and ×3^b, not under ×2 or ×3 themselves. So it is not a special case of the hypothesis. Even for (a, b) = (2, 2), it is open whether every ergodic ×4, ×9 invariant measure is absolutely continuous or finitely supported.

The averaging in steps 1 to 5 and the comparison in step 7 are elementary. All of the rigidity comes from applying the conjecture to the averaged measure ν. Without the conjecture, nothing rules out a jointly ergodic ×2^a, ×3^b invariant measure of fractional dimension.

```lean
open MeasureTheory

def Result : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN (2 ^ a)) μ μ →
    MeasurePreserving (timesN (3 ^ b)) μ μ →
    (∀ s : Set UnitAddCircle, MeasurableSet s →
      timesN (2 ^ a) ⁻¹' s = s → timesN (3 ^ b) ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0) →
    ((∀ s : Set UnitAddCircle, MeasurableSet s → μ s ≤ ((a : ENNReal) * b) * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result line for line. It has the same hypotheses: a, b ≥ 1, a probability measure, invariance under ×2^a and ×3^b, and joint ergodicity for those two maps. It has the same two conclusions: μ(S) ≤ ab·Leb(S) for every measurable S, or μ is supported on a finite set. The English also says "no positive-dimensional fractal measure", which goes slightly beyond Result, but it only explains the first conclusion and adds no new claim. One weakness: the bounded-density conclusion is weaker than it needs to be. ×2^a is exact for Lebesgue measure, so an ergodic invariant measure that is absolutely continuous must be Lebesgue. The honest statement is "μ = Lebesgue or finitely supported", so Result undersells itself.
- **From the wild part.** The conjecture is applied once, in a real way, to the averaged measure ν. Without it nothing rules out a fractal measure that is jointly ergodic under ×4 and ×9. So it is not decorative, and Result is not an instance of the ×2, ×3 statement itself, since μ need not be invariant under ×2 or ×3. Even so, a hostile referee should see little value here:
  - The reduction is a standard averaging over a finite-index subsemigroup.
  - The usual form of Furstenberg's conjecture covers every multiplicatively independent pair (p, q). Result is just that general conjecture for the pair (2^a, 3^b), proved from the (2, 3) case by a folklore argument.
  - It is a weakened special case of the conjecture as normally stated, and it is not worth keeping as a new result.
  - I answered YES only because the formal dependence on the stated (2, 3) hypothesis is real.
- **Novelty.**
  - Tal's survey (arXiv 2110.05989) states the conjecture for all multiplicatively independent (a, b).
  - The same survey notes that, by ergodic decomposition, the ergodic version is equivalent to the full conjecture.
  - It also notes that Rudolph's theorem carries over to the pairs p^{m1}q^{n1} and p^{m2}q^{n2}, provided m1·n2 − n1·m2 ≠ 0, by passing to the invertible extension. So moving between powered pairs is known technique.
  - I did not find this exact powered-pair implication written out as a stated result. It reads as folklore rather than as something new, so I call it KNOWN.
- **Search:** "Furstenberg ×2 ×3 conjecture equivalent for powers ×p^a ×q^b invariant measure averaging ergodic".

Sources:
- [Tal, Furstenberg's ×2 ×3 conjecture survey (arXiv 2110.05989)](https://arxiv.org/html/2110.05989v16)
- [Formulations of ×2 ×3 in complex analysis / operator algebras (arXiv 2410.22701)](https://arxiv.org/pdf/2410.22701)
- [Downarowicz–Huczek, empirical approach (arXiv 1901.01452)](https://arxiv.org/pdf/1901.01452)
- [Rudolph, ×2 and ×3 invariant measures and entropy](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
