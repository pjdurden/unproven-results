# Under Ulam's conjecture, large crates hold strictly more copies of any smaller convex body than unit balls

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [049-under-ulam-s-conjecture-large-crates-hold-strictly-more-copi-try1.lean](049-under-ulam-s-conjecture-large-crates-hold-strictly-more-copi-try1.lean)

## Result

Let K be any convex body in three-space whose volume is smaller than that of the unit ball. Then there is a size L0 such that for every cubical crate of side L ≥ L0 and every n ≥ 1: if n unit balls fit in the crate without overlapping, then n + 1 non-overlapping congruent copies of K fit in the same crate. Copies may be rotated and translated but not reflected.

So for large cubes the winner of a finite counting contest is decided by volume alone. The shape of K plays no role, however awkward it is. The hypothesis concerns only limiting densities of infinite arrangements. The result concerns finite arrangements in every sufficiently large crate, including the worst ones, and it has no error term.

## How it follows from the hypothesis

Write δ for maximal packing density, and let D ≥ 0 bound the distance between any two points of K.

1. **Cells.** Cut space into half-open cubes of side r. They are measurable, disjoint and cover space. They are translates of one another, their diameter is at most 3r, and their volume is r³ times that of the unit cell (`cell_cover`, `cell_disj`, `cell_vol`, `cell_scale`).
2. **From cells to density.** If a set fills at most (at least) a fraction a of every cell, then its upper density is at most (at least) a. This holds because vol B(R + c) / vol B(R) tends to 1 (`comp_upper`, `comp_lower`, `ratio_tendsto`, `ud_le`, `le_ud`).
3. **Finite to infinite.** If n copies of a convex body M fit in a crate of side L, repeat the crate periodically. Interiors of copies lie in the open crates, and the boundary of a convex set has measure zero. Hence n·vol(M)/L³ ≤ δ(M) (`fits_le`).
4. **Infinite to finite.** Suppose n + 1 copies of K do not fit in a crate of side r + 2D. In any packing, all copies touching a given cell of side r lie in a cube of side r + 2D, so at most n copies touch it. Hence δ(K) ≤ n·vol(K)/r³ (`touching_card`, `dens_le`).
5. **The hypothesis.** Suppose n ≥ 1 unit balls fit in the crate of side L but n + 1 copies of K do not. Steps 3 and 4 with r = L − 2D, joined by δ(ball) ≤ δ(K), give n·vol(ball)/L³ ≤ n·vol(K)/(L − 2D)³.
6. **Contradiction.** Cancelling n gives vol(ball)·(1 − 2D/L)³ ≤ vol(K) (`dens_compare`). This fails for all large L because vol(K) < vol(ball), and the threshold does not depend on n (`main`).

## Why the hypothesis is needed

Steps 3 and 4 hold for every convex body, but they only compare a body with its own density. The hypothesis is the only link between K and the ball, and it is used once, in step 5.

A counterexample to Ulam's conjecture would also refute the result. The following argument is informal and is not part of the Lean file. Suppose δ(K) < δ(ball), and rescale K so that its volume is just below that of the ball, which leaves δ(K) unchanged. By step 3, a crate of side L holds at most δ(K)·L³/vol(K) copies of K. By step 4 applied to the ball, the crate holds at least about δ(ball)·L³/vol(ball) balls. For large L the balls would win, contradicting the result. An outright proof of the result would therefore settle Ulam's conjecture.

```lean
/-- The closed cubical crate of side `L`. -/
def crate (L : ℝ) : Set E3 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ L}

/-- `n` congruent copies of `K` (rotated and translated, not reflected) fit in the
cubical crate of side `L` with pairwise disjoint interiors. -/
def Fits (K : Set E3) (L : ℝ) (n : ℕ) : Prop :=
  ∃ f : Fin n → (E3 ≃ₗᵢ[ℝ] E3) × E3,
    (∀ i, LinearMap.det ((f i).1.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) ∧
    (∀ i, rigidCopy K (f i).1 (f i).2 ⊆ crate L) ∧
    Pairwise (fun i j =>
      Disjoint (interior (rigidCopy K (f i).1 (f i).2))
        (interior (rigidCopy K (f j).1 (f j).2)))

/-- If a convex body has smaller volume than the unit ball, then in every large enough
cubical crate, whenever `n ≥ 1` unit balls fit, `n + 1` copies of the body fit. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    MeasureTheory.volume K < MeasureTheory.volume (Metric.closedBall (0 : E3) 1) →
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ n : ℕ, 0 < n →
      Fits (Metric.closedBall (0 : E3) 1) L n → Fits K L (n + 1)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The core sentence ("Let K be any convex body … n + 1 copies of K fit in the same crate") and the title agree with `Result`. This includes the quantifier order (L₀ depends on K but not on n), n ≥ 1, and no reflections. The gloss after it claims more:
- It says "for large cubes the winner of a finite counting contest is decided by volume alone. The shape of K plays no role." `Result` only covers vol(K) < vol(ball).
- As a general statement the gloss is false. A cube of volume 4.5 is larger than the unit ball (about 4.19). It still wins in large crates, with about L³/4.5 ≈ 0.222·L³ copies against about 0.7405·L³/4.19 ≈ 0.177·L³ balls. So shape does matter once K is larger than the ball.
- `Result` also says nothing about equal volumes.
- Fix: delete the sentence or write "if K has smaller volume than the ball, then K wins." With that change MATCH would be YES.

**FROM_WILD.** The result is not provable from known mathematics, and the hypothesis is really needed. It fails on the restatement criterion:
- Let N_K(L) be the largest number of copies of K that fit in the crate. The standard fact is N_K(L) ~ δ(K)·L³/vol(K). Steps 3 and 4 reprove this.
- Given that fact, `Result` says that vol(K) < vol(B) implies N_K(L) > N_B(L) for all large L. Since δ is scale-invariant, K can be rescaled so that its volume is just below vol(B). The statement then becomes δ(K) ≥ δ(B), which is the hypothesis.
- The submission gives this converse itself: "An outright proof of the result would therefore settle Ulam's conjecture." I agree with that argument, so the two statements are equivalent through a routine density dictionary.
- The apparent gains are automatic. The "+1", the uniformity in n and the missing error term all come from the strict volume gap, which gives a surplus of order L³ that absorbs the boundary error of order L².
- Nothing specific to balls or to Ulam's conjecture is used. The same proof works for any two convex bodies A and K with δ(A) ≤ δ(K). The conjecture enters once, as that inequality.

**NOVELTY.** I ran three web searches and read the Wikipedia article. I found no source stating this "n balls fit, so n + 1 copies of K fit" version. This was a short search, not a full literature review. The ingredients are standard:
- Conjecture and partial results, stated only in terms of density: https://en.wikipedia.org/wiki/Ulam's_packing_conjecture
- Kallus, "The 3-ball is a local pessimum for packing", also about density: https://arxiv.org/abs/1212.2551
- Optimal density defined through large cubes. The search summary says one paper cites Groemer (1963) for independence from the container, probably https://ar5iv.arxiv.org/html/1603.01094. I saw this only in the search summary and did not open the paper.
- Radin's notes, where density is taken as a limit over growing cubes (also seen only in the summary): https://web.ma.utexas.edu/users/radin/papers/examples.pdf

**Verdict.** Not worth keeping as a consequence of the conjecture. It is a clean finite reformulation of Ulam's conjecture. It could be kept under that label if the "volume alone" sentence is fixed and the converse is also formalised, so that it reads as an explicit equivalence.
