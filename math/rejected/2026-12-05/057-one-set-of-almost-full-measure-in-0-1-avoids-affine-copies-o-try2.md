# One set of almost full measure in [0,1] avoids affine copies of countably many infinite sets at once

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [057-one-set-of-almost-full-measure-in-0-1-avoids-affine-copies-o-try2.lean](057-one-set-of-almost-full-measure-in-0-1-avoids-affine-copies-o-try2.lean)

## Result
Let A_0, A_1, A_2, ... be any sequence of infinite sets of reals and let ε > 0. Then there is a measurable set E ⊆ [0,1] with |[0,1] \ E| < ε, so |E| > 1 − ε, such that E contains no affine copy x + tA_k with t ≠ 0, for any k.

The hypothesis gives one set of positive measure for one infinite set. The Result upgrades this in two ways. The measure becomes almost all of [0,1], and a single set works for countably many patterns at once. For example, one set of measure 0.999 in [0,1] can avoid every affine copy of {2^{-n}}, of {1/n}, of {n^{-1/2}}, and of every other set in the list.

## How it follows from the hypothesis
1. **Making the set measurable (`exists_measurable_avoid`).** Apply the hypothesis to an infinite set A. This gives a null-measurable set E of positive measure that avoids every copy of A. Take a measurable subset F ⊆ E that is a.e. equal to E. Then F has the same positive measure, and it still avoids every copy of A because it is a subset of E.
2. **Lebesgue density (`exists_ball_almost_full`).** Apply the Besicovitch density theorem to the complement Eᶜ. At almost every point x of E, the ratio |Eᶜ ∩ B(x,r)| / |B(x,r)| tends to the indicator of Eᶜ at x, which is 0. Because |E| > 0, such a point x exists. So for any δ > 0 there is r > 0 with |Eᶜ ∩ B(x,r)| ≤ δ · 2r.
3. **Rescaling to [0,1] (`exists_unit_almost_full`).** Let g(z) = x − r + 2rz and put F = [0,1] ∩ g⁻¹(E). The map g sends [0,1] into B(x,r), so [0,1] \ F ⊆ g⁻¹(Eᶜ ∩ B(x,r)). Translation preserves Lebesgue measure and scaling by 2r divides it by 2r. This gives |[0,1] \ F| ≤ (2r)⁻¹ · δ · 2r = δ.
4. **Copies stay forbidden after rescaling.** Suppose F contained x' + tA with t ≠ 0. Then E would contain g(x' + tA) = (x − r + 2rx') + (2rt)A, which is again an affine copy of A with nonzero ratio. That contradicts step 1.
5. **Combining countably many sets (`main`).** Choose positive weights δ_k with Σ δ_k < ε. Step 3 gives sets F_k ⊆ [0,1] that avoid copies of A_k and satisfy |[0,1] \ F_k| ≤ δ_k. Let E = ⋂ F_k. Then [0,1] \ E = ⋃ ([0,1] \ F_k), so by countable subadditivity |[0,1] \ E| ≤ Σ δ_k < ε. Since E ⊆ F_k for each k, E contains no copy of any A_k.

## Why the hypothesis is needed
Take the constant sequence A_k = A and ε = 1. The Result then gives a measurable E ⊆ [0,1] with |[0,1] \ E| < 1, so |E| > 0, and E avoids all affine copies of A. That is exactly the Erdős similarity conjecture for A; the theorem `reverse` proves this. So the Result is at least as strong as the open conjecture and cannot be proved without it. The real work in deriving it is the density-point zoom, the affine rescaling (which keeps the family of copies of A closed), and the countable union bound.

```lean
/-- For every sequence of infinite sets of reals and every `ε > 0` there is a measurable
`E ⊆ [0,1]` missing less than `ε` of `[0,1]` that contains no affine copy `x + t A_k`
(`t ≠ 0`) of any of the sets. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ k, (A k).Infinite) → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc 0 1 ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal ε ∧
      ∀ k : ℕ, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A k) ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English claim says the same thing as the Lean `Result`. Both ask for a measurable E ⊆ [0,1] with |[0,1] \ E| < ε that contains no copy x + tA_k with t ≠ 0, for any k. The added remark "|E| > 1 − ε" follows from E ⊆ [0,1], so it claims nothing extra. The example with {2^{-n}}, {1/n} and so on is only an illustration, and it is correct conditional on the hypothesis.

**2. FROM_WILD.** The hypothesis is used for real: the `reverse` direction shows Result implies the conjecture, so the two are equivalent. But Result is a routine equivalent restatement of the hypothesis, not a new consequence of it.
- The step to almost full measure is the standard Lebesgue density zoom plus affine rescaling. This is already known: Chlebík (arXiv 1512.05607) and the 50-year survey (arXiv 2412.11062) note that being unavoidable in every set of positive measure is equivalent to being unavoidable in every set whose complement has finite measure.
- The step to countably many sets is just intersecting the sets F_k and adding up the δ_k. It is not a union-type statement about the A_k, which would be harder and more interesting.

So nothing here goes past the conjecture plus textbook measure theory. This is the "restatement" case, which the rules say to mark NO.

**3. NOVELTY.** The equivalence between the positive-measure form and the almost-full-measure form is known and appears in the surveys. The countable version is an obvious corollary. I found no source that states the countable version by itself, but it adds nothing worth publishing. The related "in the large" variant (arXiv 2611.14056, Yip) is a different, harder question that I did not check. I would not keep this result.

Searches run: one query on equivalent forms of the Erdős similarity problem (density, measure close to 1, countably many sets).

Sources:
- [Chlebík, On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/html/2412.11062v2)
- [Yip, A resolution of the Erdős similarity problem in the large (arXiv 2611.14056)](https://arxiv.org/pdf/2611.14056)
- [On a topological Erdős similarity problem (arXiv 2207.03077)](https://arxiv.org/pdf/2207.03077)
