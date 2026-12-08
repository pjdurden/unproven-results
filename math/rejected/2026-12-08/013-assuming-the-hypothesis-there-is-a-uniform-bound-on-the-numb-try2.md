# Assuming the hypothesis, there is a uniform bound on the number of quadratic twists of any elliptic curve that have rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [013-assuming-the-hypothesis-there-is-a-uniform-bound-on-the-numb-try2.lean](013-assuming-the-hypothesis-there-is-a-uniform-bound-on-the-numb-try2.lean)

## Result
There is one constant N such that every elliptic curve E over ℚ has at most N quadratic twists E^(d) (d a squarefree integer) of rank greater than 21. N does not depend on E. In particular, in every quadratic twist family only finitely many members have rank above 21.

In Lean, the quadratic twist by d of a Weierstrass curve W is the short model `qtwist W d : y² = x³ − 27d²c₄(W)·x − 54d³c₆(W)`. For d = 1 this is the standard short model of W.

## How it follows from the hypothesis
1. **Invariants of the twist.** c₄(E^(d)) = 6⁴d²c₄(E) and c₆(E^(d)) = 6⁶d³c₆(E). The relation 1728Δ = c₄³ − c₆² then gives Δ(E^(d)) = 6¹²d⁶Δ(E). So E^(d) is elliptic whenever E is elliptic and d ≠ 0, and this covers every squarefree d.
2. **Number-theoretic lemma.** Let a and b be squarefree naturals with a = w²b for some rational w. Then ab is a rational square, so it is the square m² of a natural number. Since a is squarefree and a | m², we get a | m. Writing m = ak gives b = ak². Because b is squarefree, k = 1, so a = b.
3. **Isomorphic twists have the same |d|.** Suppose E^(d) = C • E^(d') for a change of variables C with scaling unit u, and put v = u⁻¹. Comparing c₄ and c₆ gives d²c₄ = v⁴d'²c₄ and d³c₆ = v⁶d'³c₆. Since Δ ≠ 0, c₄ and c₆ are not both zero.
   - If c₄ ≠ 0, the first equation gives d² = (v²d')².
   - If c₄ = 0, then c₆ ≠ 0. The second equation gives d³ = (v²d')³, and since cubing is injective, d = v²d'.
   
   In both cases |d| = v²|d'|, and step 2 gives |d| = |d'|.
4. **Counting.** The hypothesis gives a finite set S. For each bad d, pick E_d ∈ S and a change of variables with E^(d) = C_d • E_d. Now look at the map d ↦ (E_d, sign d). If two bad d have the same image, then E^(d) = (C_d C_{d'}⁻¹) • E^(d'). By step 3 they have the same |d|, and they also have the same sign, so they are equal. So the map is injective into S × Bool, and the number of bad d is at most N = 2|S| for every E.

## Why the hypothesis is needed
Without it, nothing stops a single twist family from containing infinitely many curves of rank above 21. Whether ranks in quadratic twist families are bounded, let alone uniformly in the family, is open. Mathlib has no results about Mordell–Weil ranks, so the rank bound has to come from the hypothesis. The rest of the argument shows that distinct twists are non-isomorphic in a quantitative way (at most 2-to-1), and that is what turns a finite list of exceptional curves into a bound that is the same for every family.

```lean
/-- The quadratic twist of `W` by `d`, as the short Weierstrass model
`y^2 = x^3 - 27 d^2 c₄ x - 54 d^3 c₆` (for `d = 1` this is a model of `W` itself). -/
def qtwist (W : WeierstrassCurve ℚ) (d : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0,
    a₄ := -27 * (d : ℚ) ^ 2 * W.c₄,
    a₆ := -54 * (d : ℚ) ^ 3 * W.c₆ }

/-- There is a uniform constant `N` such that every elliptic curve over `ℚ` has at most `N`
quadratic twists by squarefree integers whose rank exceeds 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ W : WeierstrassCurve ℚ, W.IsElliptic →
    ∀ s : Finset ℤ, (∀ d ∈ s, Squarefree d ∧ (21 : Cardinal) < mwRank (qtwist W d)) →
      s.card ≤ N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The Result says there is one N such that, for every elliptic W, any finite set of squarefree d whose twists all have rank > 21 has size at most N. That is a uniform bound on the high-rank squarefree twists in each family, which is what the English says. The "in particular, only finitely many per family" line follows directly, so it isn't an overclaim. Including d = 1 and negative d is harmless. Taking `Module.rank ℤ` of the point group as the rank is reasonable, since the group is finitely generated (Mordell–Weil).
- **From the wild part: no, it's a near-restatement.** The hypothesis says the whole set of curves over ℚ with rank > 21 is finite up to isomorphism, with |S| classes. Every twist family is a subfamily of all curves, so it contains at most that many isomorphism classes of high-rank curves. That gives uniformity for free, with N roughly |S| (2|S| as proved). The only extra ingredient is the textbook fact that twists by distinct squarefree d are not isomorphic over ℚ (Silverman, AEC X.5). So the hypothesis isn't really driving anything here: this is a special case obtained by restricting the finiteness to one family, plus a routine bookkeeping lemma. Unconditionally the Result is open. But under the hypothesis it's trivial, and it is much weaker than the hypothesis.
- **Novelty.** No source states this exact corollary, and that's expected, because it's the obvious specialisation. The Park–Poonen–Voight–Wood heuristics already predict ranks are uniformly bounded over ℚ, and twist families are the standard place to look for that. Recent unconditional work in twist families (e.g. Smith's moment bounds) is about averages, not "all but N twists".
- **Verdict:** not worth keeping. It's a trivial weakening of the hypothesis.

Sources:
- [arXiv 1602.01431 (PPVW)](https://arxiv.org/abs/1602.01431)
- [arXiv 2509.03274, Integral points on quadratic twists](https://arxiv.org/pdf/2509.03274)
- [arXiv 2611.21447](https://arxiv.org/pdf/2611.21447)
- [arXiv math/9912249, Ranks in quadratic twist families](https://arxiv.org/pdf/math/9912249)
- [arXiv 1506.04980](https://arxiv.org/pdf/1506.04980)
