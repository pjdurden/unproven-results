# Spectral sets in the line and the plane admit infinite packings by translates

- Hypothesis: #56 Fuglede conjecture in dimensions 1 and 2 ([file](../../hypotheses/056-fuglede-conjecture-in-dimensions-1-and-2.md), [Lean](../../formal/H056.lean))
- Date: 2026-11-28
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.lean](056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.lean)

## Result

Let d = 1 or d = 2. Let Ω ⊂ ℝ^d be measurable with 0 < |Ω| < ∞, and suppose Ω is spectral, meaning some family of exponentials e(⟨λ, x⟩), λ ∈ Λ, is an orthogonal basis of L²(Ω). Then there is an **infinite** set T of translation vectors such that the translates Ω + s and Ω + t intersect in a null set for every two distinct s, t ∈ T.

So every spectral set in ℝ or ℝ² packs infinitely many disjoint copies of itself, up to null sets. A set can fail this badly. For example, take a dense open set of finite measure, such as a union of small intervals around the rationals. Any two of its translates are dense open sets, so they meet in a nonempty open set of positive measure. The Result therefore implies that such a set is never spectral.

## How it follows from the hypothesis

1. **Spectral implies tile.** The hypothesis is applied to Ω in dimension d. Since Ω is spectral, it tiles by translations: there is a set T with Σ_{t∈T} 1_Ω(x − t) = 1 for almost every x.
2. **The tiling translates pack.** Take distinct s, t ∈ T. Suppose x − s ∈ Ω and x − t ∈ Ω. The two-element partial sum is then 1 + 1 = 2, and it is at most the full sum, which equals 1 almost everywhere. Since 2 ≤ 1 is false in [0, ∞], the set {x : x − s ∈ Ω and x − t ∈ Ω} lies in the null set where the tiling identity fails. So (Ω + s) ∩ (Ω + t) is null (`pack_of_tile`).
3. **Almost every point is covered.** If x − t ∉ Ω for every t ∈ T, every term of the sum is 0, so the sum is 0 ≠ 1. Hence almost every x lies in some Ω + t.
4. **T is infinite.** Suppose T were finite. By step 3, ℝ^d is covered, up to a null set, by the finite union of the Ω + t. Each translate has measure |Ω| because Lebesgue measure is translation invariant. This gives |ℝ^d| ≤ |T|·|Ω| < ∞. But |ℝ^d| = ∞ because d ≥ 1 (`vol_univ_pi`, computed with `Measure.pi_univ`). This is a contradiction (`infinite_of_tile`).
5. Steps 2 and 4 together give the infinite packing.

## Why the hypothesis is needed

Spectrality is a Fourier-side condition. Orthogonality gives zeros of the Fourier transform of 1_Ω, and completeness is a density statement in L²(Ω). Neither one says anything directly about where translates of Ω sit relative to each other in space. The strongest unconditional link that I know of is the weak tiling theorem of Lev and Matolcsi: a spectral set weakly tiles its complement through a positive measure ν. One can deduce from it that **some** single nonzero translate of Ω is almost disjoint from Ω. I know of no way to get an infinite family of mutually almost-disjoint translates from weak tiling, because ν may be diffuse and translates by different points of its support may overlap. The hypothesis does give such a family: it turns spectrality into a genuine tiling, which is a discrete packing that is forced to be infinite. Without the hypothesis, the Result is open for general unbounded measurable sets in ℝ and for nonconvex sets in ℝ².

```lean
open MeasureTheory

/-- Every spectral set of finite positive measure in `ℝ` or `ℝ²` admits an infinite family
of translates that are pairwise almost disjoint. -/
def Result : Prop :=
  ∀ d : ℕ, (d = 1 ∨ d = 2) →
    ∀ Ω : Set (Fin d → ℝ), MeasurableSet Ω →
      0 < volume Ω → volume Ω < ⊤ → IsSpectral Ω →
        ∃ T : Set (Fin d → ℝ), T.Infinite ∧
          ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
            volume {x : Fin d → ℝ | x - s ∈ Ω ∧ x - t ∈ Ω} = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:
- **Match.** In Lean, `{x | x - s ∈ Ω ∧ x - t ∈ Ω}` is exactly (Ω+s) ∩ (Ω+t). `T.Infinite` is the English "infinite set T". The two have the same quantifiers and side conditions: d ∈ {1,2}, Ω measurable, 0 < |Ω| < ∞, Ω spectral. The English claims nothing beyond the Lean statement. The dense-open-set example is only an illustration and is correct: two dense open sets meet in a nonempty open set, which has positive measure.
- **From wild.** The proof uses the open direction of the hypothesis, spectral ⇒ tile, applied to an arbitrary Ω. It is not a trivial instance or a restatement. After that, the steps are routine: a tiling family packs, and it must be infinite because |ℝ^d| = ∞.
  - **Caveat 1:** For bounded Ω the Result is trivial without any hypothesis, because translates placed far enough apart are disjoint. So all the content is about unbounded sets of finite measure. Fuglede's conjecture is open for those even in ℝ, so the hypothesis really is doing the work there.
  - **Caveat 2:** I tried to prove the Result without the hypothesis, using Lev–Matolcsi weak tiling (1_Ω * ν = 1_{Ω^c}, ν ≥ 0).
    - It does give a disjoint translate Ω+t for ν-almost every t, because ∫|Ω ∩ (Ω+t)| dν(t) = |Ω ∩ Ω^c| = 0.
    - ν has infinite total mass.
    - I could not build an infinite family of mutually disjoint translates. The overlap function t ↦ |(Ω+t) ∩ (Ω+t₁)| can be positive everywhere, so iterating breaks down. This matches the author's own statement of the gap.
  - **Weakness:** The Result is a weak corollary. It only says spectral sets do not behave like "dense open" sets, so it keeps a small part of the conjecture's strength. Since it is not a special case or a restatement, I still answer YES.
- **Novelty.** I searched for packing by translates of unbounded spectral sets and for weak tiling consequences. I found the Kolountzakis–Lev–Matolcsi weak-tiling papers and "Geometric implications of weak tiling". They cover convex bodies, polytopes, finite unions of intervals and Cantor sets. None of them gives an infinite-packing theorem for unbounded spectral sets of finite measure. I did not find the Result stated anywhere.

Sources:
- [Spectral sets and weak tiling (arXiv 2209.04540)](https://arxiv.org/abs/2209.04540v1)
- [Spectral sets and weak tiling (PDF)](https://arxiv.org/pdf/2209.04540)
- [Geometric implications of weak tiling (arXiv 2506.23631)](https://arxiv.org/html/2506.23631v2)
- [Weak Tiling by Unions of Non-overlapping Unit Cubes](https://arxiv.org/pdf/2609.34852)
- [BIU record: Spectral sets and weak tiling](https://cris.biu.ac.il/en/publications/spectral-sets-and-weak-tiling/fingerprints/)
- [arXiv 2410.04948](https://pdf.arxiv.org/pdf/2410.04948)
- [arXiv 1908.02794](https://arxiv.org/pdf/1908.02794v1)
- [arXiv 1505.06833](https://arxiv.org/pdf/1505.06833.pdf)
