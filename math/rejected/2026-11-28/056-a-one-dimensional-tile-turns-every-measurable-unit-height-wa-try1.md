# A one-dimensional tile turns every measurable unit-height wavy strip over it into a spectral set in the plane

- Hypothesis: #56 Fuglede conjecture in dimensions 1 and 2 ([file](../../hypotheses/056-fuglede-conjecture-in-dimensions-1-and-2.md), [Lean](../../formal/H056.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [056-a-one-dimensional-tile-turns-every-measurable-unit-height-wa-try1.lean](056-a-one-dimensional-tile-turns-every-measurable-unit-height-wa-try1.lean)

## Result

Let Ω ⊂ ℝ be a measurable set with 0 < |Ω| < ∞ that tiles ℝ by translations. Let φ : ℝ → ℝ be any measurable function, which may be discontinuous everywhere. Then the planar set

S_φ(Ω) = {(x, y) ∈ ℝ² : x ∈ Ω, φ(x) ≤ y < φ(x) + 1}

has an orthogonal basis of exponentials in L²(S_φ(Ω)).

The hypothesis is the only assumption. Ω may be unbounded, and the strip may be badly scrambled, because the vertical offset φ(x) can jump arbitrarily from one point to the next.

## How it follows from the hypothesis

1. **Measurability.** The strip in `Fin 2 → ℝ` is the preimage, under the measurable equivalence `Fin 2 → ℝ ≃ ℝ × ℝ`, of `{q | q.1 ∈ Ω ∧ φ q.1 ≤ q.2 ∧ q.2 < φ q.1 + 1}`. That set is measurable because Ω and φ are measurable.
2. **Area.** The equivalence preserves measure. By `Measure.prod_apply`, the area is the integral over x of the length of the vertical slice. That slice is the unit interval `[φ x, φ x + 1)` when x ∈ Ω and is empty otherwise. So |S_φ(Ω)| = |Ω|, which lies strictly between 0 and ∞.
3. **Floor lemma.** For real y, c and b, the conditions "b is an integer and c ≤ y − b < c + 1" hold exactly when b = ⌊y − c⌋.
4. **Pointwise tiling count.** Let Ω tile ℝ with translation set T, and let p be a point of the plane where the 1D tiling count at p₀ equals 1. Use the translation set L = {(t, k) : t ∈ T, k ∈ ℤ}. Rewrite the sum over L as a sum over ℝ × ℝ of an indicator, then split it into nested sums (`ENNReal.tsum_prod'`). By step 3, the inner sum over the second coordinate has exactly one nonzero term, at b = ⌊p₁ − φ(p₀ − a)⌋, and that term equals 1_T(a)·1_Ω(p₀ − a). The outer sum is then the 1D tiling count at p₀, which is 1.
5. **Almost everywhere.** The projection p ↦ p₀ sends the null sets of ℝ² back to null sets (`Measure.tendsto_eval_ae_ae`). So the 1D count equals 1 for almost every p, and S_φ(Ω) tiles ℝ² with L.
6. **Conclusion.** Apply the hypothesis with d = 2 to S_φ(Ω), using the direction "tiles ⇒ spectral".

## Why the hypothesis is needed

The hypothesis does all the analytic work. The tiling side of steps 1 to 5 is elementary: it is just counting and Fubini. Getting from a tile to an orthogonal exponential basis is the open direction of Fuglede's conjecture. Even with φ = 0, the result gives a complete orthogonal exponential system on Ω × [0, 1) for every one-dimensional tile Ω.

Known unconditional tools for one-dimensional tiles have real limits. The structure theory of bounded tiles together with the Coven–Meyerowitz conditions gives spectrality only in special arithmetic cases, and gives nothing for unbounded tiles. For arbitrary measurable φ, the strip is neither a product nor bounded.

Without the hypothesis, the statement would need a construction of orthogonal exponential bases from tilings, which is exactly what remains unknown.

```lean
open MeasureTheory

/-- The unit-height strip over `Ω ⊂ ℝ` with measurable "floor" `φ`, as a subset of `ℝ²`. -/
def strip (Ω : Set ℝ) (φ : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Ω ∧ φ (p 0) ≤ p 1 ∧ p 1 < φ (p 0) + 1}

def Result : Prop :=
  ∀ (Ω : Set ℝ) (φ : ℝ → ℝ), MeasurableSet Ω → Measurable φ →
    0 < volume Ω → volume Ω < ⊤ →
    (∃ T : Set ℝ, ∀ᵐ x ∂(volume : Measure ℝ),
        (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : ℝ))) = 1) →
    IsSpectral (strip Ω φ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English matches the Lean statement. Both assume Ω ⊂ ℝ is measurable with 0 < |Ω| < ∞, φ is measurable, and Ω tiles ℝ by some T. Both conclude that the half-open unit-height strip over Ω, with floor φ, satisfies `IsSpectral`. The English adds nothing beyond that.

**2. FROM_WILD: NO.** The result is a restatement of the d = 1 "tile ⇒ spectral" half of the hypothesis. The wavy strip only decorates it.
- **The strip reduces to Ω by an elementary argument.** For each x, every vertical slice is a half-open unit interval [φ(x), φ(x)+1). The functions e(ky), k ∈ ℤ, form an orthonormal basis on any such interval, wherever it starts. Expanding each slice in that basis gives L²(S_φ(Ω)) ≅ ⊕_{k∈ℤ} L²(Ω). So if Λ is a spectrum for Ω, then Λ × ℤ is a spectrum for the strip. This works for any measurable φ, and it needs no tiling or Fuglede input. The write-up says that for arbitrary φ "the strip is neither a product nor bounded", as if that makes the problem harder. That is misleading: the jagged floor costs nothing.
- **The reverse direction also holds, so this is a restatement, not just a consequence.** Take φ = 0, so the strip is Ω × [0,1). Greenfeld–Lev proved that if I × Ω is spectral for an interval I, then Ω is spectral. So Result implies that every finite-measure tile of ℝ is spectral. Combined with the fibre argument above, Result is equivalent to the 1D tile ⇒ spectral direction. That direction is a sub-case of the hypothesis.
- **The d = 2 route is a detour.** The proof applies the hypothesis with d = 2, after lifting the tiling with T × ℤ. That step is honest but adds no content. It wraps the open 1D statement in a 2D special case.
- **Summary.** The open part does carry the weight: 1D tile ⇒ spectral is still open, since bounded tiles need the Coven–Meyerowitz condition (T2) and the unbounded case is unknown. But the result is that open statement plus a standard fibre decomposition. It is not a new consequence.

**3. NOVELTY: KNOWN.** I ran one web search. I found no paper on wavy strips specifically. The building blocks are standard:
- **Fibre/product argument:** a spectrum for Ω gives one for Ω × I. This is classical.
- **Converse:** Greenfeld–Lev, "I × Ω spectral ⇒ Ω spectral", cited in [arXiv 1606.02452](https://ar5iv.labs.arxiv.org/html/1606.02452).
- **Status of 1D Fuglede:** for background, see [Łaba, math/0002067](https://arxiv.org/pdf/math/0002067), [arXiv 1102.5557](https://arxiv.org/pdf/1102.5557), [arXiv 1002.4525](https://arxiv.org/pdf/1002.4525) and the [survey 2408.15361](https://arxiv.org/pdf/2408.15361).

The "wavy strip" version is a trivial variant of known reductions, not a new result.

**Verdict: not worth keeping.**

Sources:
- [Packing near the tiling density and exponential bases for product domains](https://ar5iv.labs.arxiv.org/html/1606.02452)
- [Fuglede's conjecture for a union of two intervals](https://arxiv.org/pdf/math/0002067)
- [Periodicity of the spectrum of a finite union of intervals](https://arxiv.org/pdf/1102.5557)
- [Spectrum is periodic for n-intervals](https://arxiv.org/pdf/1002.4525)
- [Orthogonal Fourier Analysis on Domains](https://arxiv.org/pdf/2408.15361)
- [Spectrality of a measure consisting of two line segments](https://arxiv.org/html/2501.11367v1)
