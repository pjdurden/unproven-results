# All but finitely many rational j-invariants carry only elliptic curves of rank at most 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [013-all-but-finitely-many-rational-j-invariants-carry-only-ellip-try1.lean](013-all-but-finitely-many-rational-j-invariants-carry-only-ellip-try1.lean)

## Result

There is a finite set `J` of rational numbers such that for every rational number `q` outside `J`:

1. some elliptic curve over `ℚ` has `j`-invariant `q`, and
2. *every* elliptic curve over `ℚ` with `j`-invariant `q` has Mordell-Weil rank at most `21`.

Moreover there are infinitely many such `q`, and two elliptic curves with different `j`-invariants are never `ℚ`-isomorphic.

Read together: for infinitely many values `q`, the entire family of elliptic curves over `ℚ` with `j`-invariant `q` (a family of pairwise non-isomorphic curves, containing all the twists of any one of its members) is nonempty and consists exclusively of curves of rank at most `21`. The bound is thus transferred from "all but finitely many curves" to "all curves over all but finitely many `j`".

## How it follows from the hypothesis

1. The `j`-invariant is invariant under an admissible change of variables: `(C • W).j = W.j`.
2. Ellipticity is stable under the action, and the action is by a group, so if `W = C • E` with `W` elliptic then `E = C⁻¹ • W` is elliptic too.
3. The hypothesis supplies a finite set `S` of Weierstrass curves. Put `J := S.image jOrZero`, where `jOrZero E` is the `j`-invariant of `E` when `E` is elliptic and `0` otherwise. `J` is finite because `S` is.
4. Let `q ∉ J` and let `W` be elliptic with `j`-invariant `q`. If `W` had rank greater than `21`, the hypothesis would give `E ∈ S` and `C` with `W = C • E`. By step 2, `E` is elliptic, and by step 1, `jOrZero E = E.j = (C • E).j = W.j = q`, so `q ∈ J`, a contradiction. Hence the rank of `W` is at most `21`.
5. Non-vacuity: `WeierstrassCurve.ofJ q` is an elliptic curve with `j`-invariant `q`, for every rational `q`, so every `q ∉ J` is actually realised.
6. `ℚ` is infinite and `J` is finite, so the complement of `J` is infinite: there are infinitely many good `q`.
7. Finally, by step 1 again, if `W = C • W'` then their `j`-invariants coincide; so curves with distinct `j`-invariants are pairwise non-isomorphic, and for each good `q` the bound in step 4 covers all of the infinitely many pairwise non-isomorphic curves sharing that `j`-invariant.

## Why the hypothesis is needed

Clause 2 is the whole content, and it is a uniform rank bound over infinite families of pairwise non-isomorphic curves. Nothing in Mathlib computes a single Mordell-Weil rank, and unconditionally no bound of any kind is known for the ranks occurring in a family of curves with fixed `j`-invariant; curves of rank at least 32 are known, so no small absolute bound is provable by exhibiting examples. The hypothesis is about finiteness up to isomorphism, which by itself says nothing about any single `j`-invariant class; only after step 1 converts the finitely many exceptional isomorphism classes into finitely many exceptional `j`-invariants does the bound become a statement about complete, infinite `j`-classes. Clauses 1, 3 and 4 are unconditional and serve to make clause 2 non-vacuous and to show the families it controls are genuinely infinite in both directions.

```lean
/-- `HasJInvariant W q` says that `W` is an elliptic curve over `ℚ` whose `j`-invariant
is the rational number `q`. -/
def HasJInvariant (W : WeierstrassCurve ℚ) (q : ℚ) : Prop :=
  ∃ _ : W.IsElliptic, W.j = q

/-- There is a finite set `J` of rational numbers such that every `q` outside `J` is the
`j`-invariant of some elliptic curve over `ℚ`, and every elliptic curve over `ℚ` with
`j`-invariant `q` has Mordell-Weil rank at most `21`; there are infinitely many such `q`,
and elliptic curves with distinct `j`-invariants are never `ℚ`-isomorphic. -/
def Result : Prop :=
  ∃ J : Finset ℚ,
    (∀ q : ℚ, q ∉ J → ∃ W : WeierstrassCurve ℚ, HasJInvariant W q) ∧
    (∀ q : ℚ, q ∉ J → ∀ W : WeierstrassCurve ℚ, HasJInvariant W q → mwRank W ≤ 21) ∧
    ((↑J : Set ℚ)ᶜ).Infinite ∧
    (∀ (q q' : ℚ) (W W' : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
      HasJInvariant W q → HasJInvariant W' q' → W = C • W' → q = q')
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**(1) MATCH ,  the English overclaims beyond `Result`.** The three numbered clauses plus "moreover" do track the Lean. But the "Read together" paragraph asserts that the family of curves with a fixed `j`-invariant is "a family of pairwise non-isomorphic curves, containing all the twists of any one of its members," and step 7 closes with "the infinitely many pairwise non-isomorphic curves sharing that `j`-invariant." Neither is in `Result`, and the first is simply false: the last clause of `Result` is only the one-way implication `W = C • W' → j W = j W'`, i.e. `j`-invariance under `VariableChange`. The converse (distinct curves with equal `j` are non-isomorphic) is not stated and does not hold ,  isomorphic curves share a `j`-invariant, so each `j`-class is a union of isomorphism classes, not a set of pairwise non-isomorphic curves. Nor does `Result` contain anything saying a `j`-class is infinite, or that it contains all twists. The narrative is doing the work that the formal statement does not. That alone forces NO.

Secondary modelling wobble: `mwRank := Module.rank ℤ W.toAffine.Point` is the `ℤ`-rank of the whole point group; it coincides with Mordell–Weil rank only granted finite generation (Mordell–Weil), which is nowhere invoked and is not needed for the derivation ,  so the statement is formally about a cardinal that happens to agree with rank, which is fine but means `Result` is not quite "Mordell–Weil rank" as the docstring advertises.

**(2) FROM_WILD ,  this is a restatement, not a consequence.** The hypothesis already bounds *every* curve outside a finite set of isomorphism classes. `Result` does nothing but push that finite set forward along `j`, using one unconditional fact (`(C • W).j = W.j`), and the three remaining clauses (`ofJ` surjectivity, `ℚ` infinite minus a Finset is infinite, `j` is an iso-invariant) are flagged unconditional by the author's own write-up. There is no new quantifier structure: "all but finitely many curves" and "all curves with all but finitely many `j`" are the same statement once you know `j` is an invariant and each `j`-fibre is a single finite union of iso classes' worth of exceptions. The claim in "Why the hypothesis is needed" that only step 1 "converts the finitely many exceptional isomorphism classes into finitely many exceptional `j`-invariants" is an accurate description of a `Finset.image` call, which is precisely the trivial/instantiated use the referee criterion excludes. Notably the English's framing ,  that the bound now covers whole twist families ,  is the *weak* direction: PPVW's own table predicts a bound of 5 for quadratic twists of a fixed curve, 9 for quartic twists of `y² = x³ − x`, 13 for sextic twists of `y² = x³ − 1`, so fixed-`j` families are expected to be far better behaved than the global 21. Restricting attention to them is a weakening dressed as a transfer.

**(3) NOVELTY ,  KNOWN.** Searched: `Park Poonen Voight Wood heuristic rank 21 elliptic curves finitely many`; `bounded rank elliptic curves fixed j-invariant twists "rank at most 21"`. The hypothesis is verbatim the PPVW prediction ([arXiv:1602.01431](https://arxiv.org/abs/1602.01431), [JEMS 2019](https://ems.press/journals/jems/articles/16228?na), [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)), and PPVW themselves tabulate per-family rank bounds including fixed-twist families, so the "fixed `j`" reading is in the source paper's own framework rather than new. Uniform boundedness of ranks in fixed-`j` families is separately known to follow from a Lang-type conjecture (Pasten, [arXiv:1805.11205](https://arxiv.org/pdf/1805.11205), cited in [Garcia-Fritz–Pasten, arXiv:1910.14485](https://arxiv.org/pdf/1910.14485)) ,  i.e. the fixed-`j` case is a recognised, already-studied sub-question with its own conditional literature, not a discovery.

**Verdict: not worth keeping.** Lean checking a `Finset.image` plus `j`-invariance adds no mathematical information to the hypothesis, and the prose attached to it asserts two things the formal `Result` does not, one of them false.
