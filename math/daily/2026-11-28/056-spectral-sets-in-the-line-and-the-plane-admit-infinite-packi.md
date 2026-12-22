# Spectral sets in the line and the plane admit infinite packings by translates

- Hypothesis: #56 Fuglede conjecture in dimensions 1 and 2 ([file](../../hypotheses/056-fuglede-conjecture-in-dimensions-1-and-2.md), [Lean](../../formal/H056.lean))
- Date: 2026-11-28
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.lean](056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.lean)
- Paper (preprint): [056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.pdf](056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.pdf) ([LaTeX source](056-spectral-sets-in-the-line-and-the-plane-admit-infinite-packi.tex)), DOI [10.5281/zenodo.25513384](https://doi.org/10.5281/zenodo.25513384)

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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
**Summary:** nothing here is proved. All four items are `def`s, so the snippet only defines propositions and asserts nothing. `Result` also does not use `Hypothesis`. `Result` is the proposition stated below, with no conditional attached. Whether it holds is a separate question.

## `expChar l x`
For `l, x : Fin d → ℝ` (vectors in ℝ^d), it is the complex number exp(2πi·⟨l,x⟩), where ⟨l,x⟩ = Σᵢ lᵢxᵢ is computed in ℝ and then cast to ℂ. This is a genuine total function with no junk values. When d = 0 the sum is empty, so expChar is identically 1.

## `IsSpectral Ω`
There exists a set Λ ⊆ ℝ^d such that both of these hold:

1. **Orthogonality:** for all l, m ∈ Λ with l ≠ m, the Bochner integral ∫_Ω e_l(x)·conj(e_m(x)) dx equals 0. The measure is Lebesgue restricted to Ω.
2. **Completeness:** for every f : ℝ^d → ℂ that is a.e.-strongly measurable and square-integrable with respect to Lebesgue measure restricted to Ω: if ∫_Ω f·conj(e_l) = 0 for every l ∈ Λ, then f = 0 almost everywhere on Ω.

Junk values and edge cases:
- **Bochner junk:** a non-integrable integrand has integral 0. If vol(Ω) = ∞, then |e_l·conj(e_m)| = 1 is not integrable, so condition 1 holds automatically. Every use in this snippet assumes 0 < vol(Ω) < ∞. In that case e_l·conj(e_m) is bounded and continuous, and every L² function is in L¹, so both conditions mean what they say.
- **No normalization:** each e_l has L²(Ω)-norm² equal to vol(Ω), not 1. That is fine because only an *orthogonal* basis is asked for.
- **Empty Λ:** this is allowed. Then condition 2 says every L² function vanishes a.e. on Ω, which happens exactly when vol(Ω) = 0. The hypothesis 0 < vol(Ω) excludes this case.
- **Size of Λ:** countability is not required, but it follows. The e_l are nonzero and pairwise orthogonal in a separable space.
- **Values of f:** f is defined on all of ℝ^d, but only its values on Ω (a.e.) matter.

Under 0 < vol(Ω) < ∞, this is exactly the standard notion of "spectral".

## `IsTranslationalTile Ω`
There exists a set T ⊆ ℝ^d such that, for Lebesgue-a.e. x, the sum Σ'_{t∈T} 1_Ω(x − t) equals 1. The sum is in `ENNReal`, so it always converges, possibly to ⊤. It therefore counts #{t ∈ T : x ∈ t + Ω}, and the condition says a.e. x lies in exactly one translate t + Ω.

T need not be countable or measurable. When vol(Ω) > 0 it is forced to be countable anyway: the translates have positive measure and are pairwise a.e.-disjoint, because a point in two of them gives a count of at least 2. When vol(Ω) < ∞ and d ≥ 1, T is forced to be infinite.

## `Hypothesis`
For d = 1 and d = 2 only: every Lebesgue-measurable Ω ⊆ ℝ^d with 0 < vol(Ω) < ∞ is spectral if and only if it tiles by translations, in the senses above.

This is the Fuglede conjecture in dimensions 1 and 2. As far as I know it is open in general in both dimensions. It is known in special cases, such as convex sets. It is false for d ≥ 3. It is only defined here: it is not assumed and not used.

## `Result`
For d ∈ {1, 2}, for every measurable Ω ⊆ ℝ^d with 0 < vol(Ω) < ∞ that is spectral, there exists a set T ⊆ ℝ^d with these properties:
- T is infinite. Countably infinite is enough, and T need not be measurable.
- For all s, t ∈ T with s ≠ t, the set {x : x − s ∈ Ω and x − t ∈ Ω} = (s + Ω) ∩ (t + Ω) has Lebesgue (outer) measure 0.

In other words, Ω has infinitely many pairwise almost-disjoint translates, which is an infinite packing. It does not say the translates cover anything, and it says nothing about density.

Points to note:
- **Excluding d = 0 matters.** ℝ⁰ is a single point carrying Dirac measure of mass 1, so `T.Infinite` would be impossible there.
- **The statement is not trivial.** For bounded Ω you can just space out translates along an axis. But take a dense open Ω of finite measure, such as small intervals around the rationals. Any two of its translates meet in a nonempty open set, which has positive measure. So spectrality has to do real work.
- **`Hypothesis` would imply `Result`.** A tiling set is infinite and pairwise a.e.-disjoint, so spectral ⇒ tile ⇒ such a T exists. That looks like the intended theorem, `Hypothesis → Result`. As written, though, `Result` is the unconditional statement, with no Fuglede assumption.
- **No other junk.** Natural-number subtraction, division by zero and default values do not appear. The only junk-sensitive spot is the Bochner integral, and the finite-measure hypothesis removes it.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**1. Match.** The English statement matches the Lean `Result` exactly. Both cover d ∈ {1,2}, a measurable Ω with 0 < |Ω| < ∞, and spectral Ω. Both conclude that there is an infinite T whose translates are pairwise almost disjoint: (s+Ω) ∩ (t+Ω) is null. The English adds nothing beyond that.

There is one inaccuracy outside the claim itself. The commentary says the Result is open "for nonconvex sets in ℝ²". That overstates it. For any bounded Ω the Result is trivial: space the translates out along an axis. So the only open part, in either dimension, is unbounded sets of finite measure. Unbounded spectral sets do exist, including nowhere-dense ones (see Kolountzakis–Lev–Matolcsi), so that class is not empty.

**2. From the wild part.** The proof uses exactly one direction of the conjecture, spectral ⇒ tile, which is the open direction. After that it is routine: a tiling set is an infinite family of pairwise almost-disjoint translates. The hypothesis is not used trivially or just as decoration, and the Result is not a special case of it. It is a much weaker consequence.

I checked whether the Result already follows from known mathematics:
- Lev–Matolcsi weak tiling gives 1_Ω ∗ ν = 1_{Ω^c}. Integrating over Ω shows ν is concentrated on G = {t : |Ω ∩ (Ω+t)| = 0}. G is closed and symmetric, and since ν has infinite mass, G is unbounded.
- An infinite packing needs more: an infinite T with T − T ⊆ G. That is an infinite clique in a graph, and nothing I know of forces one.
- φ = 1_Ω ∗ 1_{−Ω} lies in C₀, but that only says φ → 0. It does not make φ vanish exactly.

So I could not find a way to get the Result unconditionally. The submission's own explanation of why the hypothesis is needed is correct.

**Referee concerns (why it may not be worth much):**
- The mathematical content is thin. It is "tiling ⇒ infinite packing" bolted onto the conjecture, and the deduction takes a few lines.
- The only case with content is unbounded finite-measure spectral sets in ℝ or ℝ². That is a niche, and the claim is a far weaker statement than the hypothesis.
- The headline example (a dense open set is never spectral) also follows unconditionally. If φ > 0 everywhere, then G = ∅. That contradicts weak tiling, since ν ≠ 0. So the example shows nothing conditional.

**3. Novelty.** I did two searches and found no paper proving, or posing as a problem, "every spectral set has an infinite packing by translates":
- "spectral set packing by translates infinite family almost disjoint translates unbounded"
- Kolountzakis–Lev–Matolcsi weak tiling and its follow-ups

The arXiv abstract of "Geometric implications of weak tiling" (2506.23631) does not mention packings. I could not read the full text of the KLM paper: the fetch returned an undecodable PDF. So it is unconfirmed whether it remarks on packings.

Sources:
- [Kolountzakis–Lev–Matolcsi, Spectral sets and weak tiling (arXiv 2209.04540)](https://arxiv.org/abs/2209.04540v3)
- [KLM PDF](https://eigen-space.org/mk/ps/klm.pdf)
- [Geometric implications of weak tiling (arXiv 2506.23631)](https://arxiv.org/abs/2506.23631)
- [A lonely weak tile (arXiv 2410.04948)](https://arxiv.org/pdf/2410.04948)
- [Kolountzakis, Packing, tiling, orthogonality and completeness](https://arxiv.org/html/math/9904066)
- [Packing near the tiling density and exponential bases for product domains](https://arxiv.org/abs/1606.02452)
- [Turán and Delsarte problems and their duals (packing definition)](https://arxiv.org/pdf/2510.10172)
- [Wikipedia: Fuglede's conjecture](https://en.wikipedia.org/wiki/Fuglede's_conjecture)
