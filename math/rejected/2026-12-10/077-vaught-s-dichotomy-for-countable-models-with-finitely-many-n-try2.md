# Vaught's dichotomy for countable models with finitely many named points

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-countable-models-with-finitely-many-n-try2.lean](077-vaught-s-dichotomy-for-countable-models-with-finitely-many-n-try2.lean)

## Result
Let T be a complete first-order theory in a countable language, and fix n ≥ 0. Count the countable models of T that carry an ordered tuple of n+1 distinguished elements. Two such pointed models count as the same when some L-isomorphism between them sends one tuple to the other, coordinate by coordinate. The number of these pointed models is then either at most ℵ₀ or exactly 2^ℵ₀.

Put another way, Vaught's dichotomy holds for the theory T(c₀,…,cₙ) with n+1 new constants. That theory is usually incomplete. It can have 2^ℵ₀ completions, one for each complete (n+1)-type of T. The usual route to such a statement applies the conjecture to every completion and then uses a perfect-set argument on the type space. The proof below uses neither.

## How it follows from the hypothesis
Let C be the set of isomorphism classes of countable models of T. Let P be the set of classes of (n+1)-pointed countable models.

1. If two countable models of T give the same class in C, then there is an L-isomorphism between them. This is `exists_iso_of_mk_eq`, proved by lifting a Prop-valued invariant through the quotient.
2. Forgetting the points gives a well-defined map P → C. The map is onto because every model is nonempty, so any model can be pointed by a constant tuple. Hence #C ≤ #P (`mk_classes_le_pointed`).
3. For each class c, pick a representative model. It is countable, so a surjection from ℕ lists its (n+1)-tuples. Send (c, k) to the representative with its k-th tuple. This map C × ℕ → P is onto: given a pointed model (M, v), move v along an isomorphism from M to the representative of its class. Hence #P ≤ #C · ℵ₀ (`mk_pointed_le`).
4. Apply the hypothesis to T:
   - If #C ≤ ℵ₀, then #P ≤ ℵ₀ · ℵ₀ = ℵ₀.
   - If #C = 𝔠, then 𝔠 ≤ #P ≤ 𝔠 · ℵ₀ = 𝔠.

## Why the hypothesis is needed
Steps 2 and 3 together show that the pointed dichotomy for any single n implies Vaught's dichotomy for T. If ℵ₀ < #C < 𝔠, then ℵ₀ < #P ≤ #C · ℵ₀ = #C < 𝔠. So Result cannot be proved without the conjecture, which is open.

Result is also not just the hypothesis applied to some other complete theory. The theory of the pointed models is generally incomplete and can have 2^ℵ₀ completions, so the hypothesis does not apply to it directly. The argument rests on the squeeze #C ≤ #P ≤ ℵ₀ · #C, together with the hypothesis on T alone. When there are uncountably many types, no perfect-set theorem is needed: T itself then has uncountably many countable models, and the hypothesis forces the count up to 𝔠.

```lean
open FirstOrder FirstOrder.Language

/-- Countable models of `T` together with an ordered tuple of `n + 1` points. -/
abbrev PointedCountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ) :
    Type 1 :=
  Σ M : CountableModel T, (Fin (n + 1) → (M.1 : Type))

/-- Isomorphism of pointed models: an `L`-isomorphism carrying the tuple to the tuple. -/
abbrev PointedIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ)
    (x y : PointedCountableModel T n) : Prop :=
  ∃ e : x.1.1 ≃[L] y.1.1, ∀ i, e (x.2 i) = y.2 i

/-- Isomorphism classes of countable models of `T` with `n + 1` named points. -/
def PointedClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) (n : ℕ) : Type 1 :=
  Quot (PointedIsoRel T n)

/-- Vaught's dichotomy for countable models with finitely many named points. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → ∀ n : ℕ,
      Cardinal.mk (PointedClasses T n) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (PointedClasses T n) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches `Result`. Both count countable models of T with an ordered (n+1)-tuple of points, up to L-isomorphism that carries one tuple to the other, and conclude "≤ ℵ₀ or = 𝔠" for every n. The side remarks about T(c₀,…,cₙ) being incomplete and having up to 2^ℵ₀ completions are commentary, not extra claims. One small point: the Lean version counts countable models with carrier in `Type 0`, which is the standard encoding.
- **From wild: NO, because `Result` is just the hypothesis restated.** The argument is a cardinality squeeze: #C ≤ #P ≤ ℵ₀·#C. A countable model has only countably many tuples, and every model is nonempty. Neither fact says anything about model theory. The squeeze makes the dichotomy for P equivalent to the dichotomy for C for each fixed n, and the submission admits this in "Why the hypothesis is needed." So `Result` is the hypothesis for T, carried through a map that is surjective with countable fibres. It does depend on the conjecture, but only by bookkeeping. That is a restatement in the sense of the rubric, so the answer is NO.
- **The "no perfect-set argument needed" claim is misleading.** That argument is only needed for the harder statement: the dichotomy for every completion of T(c̄) separately, or for countable incomplete theories in general. `Result` is not that statement. It counts pointed models of T all together. That count is bounded by ℵ₀·I(T, ℵ₀) for elementary reasons, so a type-space argument never comes up. The proof avoids the hard version by proving the easy one.
- **Nothing new mathematically.** The bound I(T(c̄), ℵ₀) ≤ ℵ₀·I(T, ℵ₀), and "Vaught's conjecture is unchanged by naming finitely many constants," are standard tools. They appear, for example, in the usual argument that a theory never has exactly two countable models, and in reductions in the Vaught-conjecture literature. The Lean proof is a correct formalisation of that folklore and adds nothing about the conjecture itself.
- **Search.** I ran one search: "Vaught conjecture equivalent adding finitely many constants countable models naming tuple". It found no source stating this exact pointed-model dichotomy as a named result, hence NOT FOUND. That reflects how trivial it is, not that it is new. It found related material: the Wikipedia page, Marker's notes on constants used in Ehrenfeucht-style "never exactly 2 models" arguments, arXiv 2508.06854, and Zhu's slides on equivalent forms of the conjecture.
- **Verdict:** not worth keeping. It is a correct formalisation of a trivial equivalent form of the hypothesis.

Sources:
- [Vaught conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Marker, infinitary logic notes](https://logic.amu.edu.pl/images/1/1f/Markerinfinitary5.pdf)
- [Zhu, Vaught's conjecture talk](https://web.math.wisc.edu/logic/talks/241008-Zhu.pdf)
