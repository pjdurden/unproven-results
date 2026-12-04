# Vaught's dichotomy for countable theories with countably many completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-countable-theories-with-countably-man-try1.lean](077-vaught-s-dichotomy-for-countable-theories-with-countably-man-try1.lean)

## Result
Let L be a countable first-order language and T any theory in L. T need not be complete. Call a theory a completion of T if it is the complete theory of some model of T. Suppose T has only countably many completions. Then T has either at most ℵ₀ or exactly 2^ℵ₀ countable models, counted up to isomorphism.

## How it follows from the hypothesis
1. Every completion S of T equals `completeTheory M` for some model M of T. So S contains T (`subset_of_mem_completions`), and S is complete (`completeTheory.isComplete`). Applying the hypothesis to S shows that S has at most ℵ₀ or exactly 2^ℵ₀ countable models up to isomorphism.
2. A countable model of a completion S is also a model of T (`Model.mono`). This gives a map `liftClass` from the isomorphism classes of models of S to those of T. The map is injective because both sides use the same isomorphism relation, and `iso_of_mk_eq` recovers an isomorphism from two equal classes.
3. Putting these maps together gives `toT : (Σ S, classes of S) → classes of T`. This map is surjective: any countable model M of T is a model of its own complete theory (`ownModel`), and that model maps back to M.
4. Case 1: every completion has at most ℵ₀ classes. The sigma type is then a countable union of countable sets. The classes of T are a surjective image of it, so they are countable too.
5. Case 2: some completion S₀ has exactly 2^ℵ₀ classes. The injection from step 2 shows that T has at least 2^ℵ₀ classes. For the upper bound, step 1 says each summand has at most 2^ℵ₀ classes. The surjection from step 3 then bounds the classes of T by ℵ₀ · 2^ℵ₀ = 2^ℵ₀.

## Why the hypothesis is needed
A complete theory has exactly one completion. Vaught's conjecture is therefore the one-completion case of the Result, and the `reverse` theorem proves formally that the Result implies the Hypothesis. Proving the Result without the hypothesis would settle Vaught's conjecture, which is open. The forward direction still takes real work. The models of T are split up by their complete theories, each part is counted on its own, and the counts are added. The total stays inside the dichotomy only because T has countably many completions and ℵ₀ · 2^ℵ₀ = 2^ℵ₀.

```lean
open FirstOrder FirstOrder.Language in
/-- The completions of `T`: complete theories of models of `T`. -/
def Completions {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Set L.Theory :=
  {S | ∃ M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T, S = L.completeTheory M}

/-- A countable theory with countably many completions has at most countably many or
exactly continuum many countable models up to isomorphism. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Completions T).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`. The language is countable, T is arbitrary, a completion means the complete theory of some model of T, and models are counted as countable models (in `Type 0`) up to L-isomorphism. Limiting completions to models in `Type 0` loses nothing, by downward Löwenheim–Skolem. The English claims nothing beyond what `Result` says.
- **From wild.** The Result is equivalent to the Hypothesis: one direction is the `reverse` theorem, the other uses only routine cardinal arithmetic. That makes it a restatement, so the answer is NO.
  - The forward proof splits the models of T by their complete theory, applies Vaught's conjecture to each part, and adds the counts. The total stays countable, or equal to the continuum, because ℵ₀·ℵ₀ = ℵ₀ and ℵ₀·2^ℵ₀ = 2^ℵ₀.
  - The hypothesis is used on each completion separately. No new mathematics is involved.
  - The countably-many-completions condition is not a real restriction either. If T has uncountably many completions, they form an uncountable closed subset of the Stone space, so they contain a perfect set. Then T already has 2^ℵ₀ non-isomorphic countable models. So the Result is just Vaught's conjecture for all countable theories, a form people already use.
  - The "Why the hypothesis is needed" section admits this itself: the Hypothesis is the one-completion case.
- **Novelty.** Reducing incomplete theories to complete ones is a standard folklore remark. Vaught's conjecture is often stated for arbitrary countable theories for this reason. One search ("Vaught's conjecture incomplete theories countably many completions") found only the complete-theory statement and no source for this extension. So KNOWN rests on the standard reduction, not on a citation I found.
- **Verdict.** Not worth keeping. It is a near-tautological repackaging of the conjecture.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.com/wiki/Vaught_conjecture)
- [An instance of Vaught's conjecture using algebraic logic (arXiv 1304.0883)](https://ar5iv.arxiv.org/html/1304.0883)
- [Kearnes notes on Vaught](https://math.colorado.edu/~kearnes/Teaching/Courses/S20/vaught2.pdf.gz)
