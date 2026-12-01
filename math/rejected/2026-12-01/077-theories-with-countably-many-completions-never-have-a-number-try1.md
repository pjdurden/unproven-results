# Theories with countably many completions never have a number of countable models strictly between ℵ₀ and 𝔠

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [077-theories-with-countably-many-completions-never-have-a-number-try1.lean](077-theories-with-countably-many-completions-never-have-a-number-try1.lean)

## Result
Let T be any first-order theory in a countable language. T need not be complete. Suppose its countable models realize only countably many complete theories, that is, only countably many elementary equivalence classes. Then the number of countable models of T, counted up to isomorphism, is either at most ℵ₀ or at least 2^ℵ₀. So no such theory has an uncountable number of countable models that is still below the continuum.

## How it follows from the hypothesis
1. Let M be a countable model of T. Then M is also a model of its own complete theory Th(M), and T ⊆ Th(M) (`subset_complete`, `toComplete`).
2. Suppose T ⊆ C. Then every countable model of C is a countable model of T, with the same carrier and the same structure (`restrict`). This respects isomorphism, so it gives a map from the isomorphism classes of C to those of T (`liftR`).
3. That map is injective. To see this, use the predicate "is isomorphic to N" on classes of T. It is well defined because isomorphisms compose and invert. Applying it to two equal images shows that the two original models are isomorphic (`isoTo`, `liftR_injective`).
4. Let S be the set of complete theories realized by countable models of T. Each C in S has the form Th(M). So T ⊆ C, and C is complete because M is nonempty.
5. Consider the map from Σ over C ∈ S of (classes of C) to (classes of T) given by step 2. It is surjective: the class of M is the image of M viewed as a model of Th(M) (`gather_surjective`).
6. Case A: every C ∈ S has at most ℵ₀ countable models. S is countable, so the sigma type is countable. Its image under the surjection is therefore countable too. That image is all of T's classes, so T has at most ℵ₀ classes.
7. Case B: some C ∈ S has more than ℵ₀ countable models. C is complete by step 4, so the Hypothesis says C has exactly 𝔠 classes. Step 3 injects them into the classes of T, so T has at least 𝔠 classes.

## Why the hypothesis is needed
If T is complete, all its countable models have the same complete theory. Then S has one element and the countability assumption holds automatically. In that case the Result says that no complete countable theory has a number of countable models strictly between ℵ₀ and 2^ℵ₀. Combined with the standard upper bound of 2^ℵ₀, that is Vaught's conjecture itself, which is open. Mathlib also lacks Morley's analysis, descriptive set theory and the perfect set dichotomy, so there is no route to the Result that avoids the Hypothesis. The Hypothesis supplies exactly the missing gap in step 7, and steps 1 to 6 carry that fact from complete theories over to incomplete ones.

```lean
open FirstOrder FirstOrder.Language in
/-- For any theory in a countable language whose countable models realize only countably
many complete theories, the number of countable models up to isomorphism is either at
most countable or at least the continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Set.range (fun M : CountableModel T => L.completeTheory M.1)).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.continuum ≤ Cardinal.mk (CountableModelClasses T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the count is either at most ℵ₀ or at least 2^ℵ₀, for any T in a countable language whose countable models realize only countably many complete theories. The Lean Result says the same: `≤ aleph0 ∨ continuum ≤`, with countability of `Set.range completeTheory` as the hypothesis. The title's "never strictly between ℵ₀ and 𝔠" is equivalent because cardinals are linearly ordered. The English doesn't claim more than the Lean does.
- **From the wild part: no, because this is Vaught's conjecture again.** The writeup admits that when T is complete, the side condition holds automatically and the Result becomes "no count strictly between ℵ₀ and 𝔠". With the standard upper bound of 𝔠, that is Vaught's conjecture itself. So the Result is just as hard as the Hypothesis and is essentially equivalent to it, not a new consequence.
- **The extension to incomplete T adds nothing.** It is a countable union (the countable-many-completions case) plus an injection of one completion's models into T's models. That is routine, and the literature already lists versions of Vaught's conjecture for incomplete theories as standard variants.
- **The side condition is probably redundant.** By my own reasoning (not something I found in a source): the completions of T form a closed subset of a Cantor-type space. A closed set there is either countable or has size 𝔠. Every completion in a countable language has a countable model. So if there are uncountably many completions, there are 𝔠 of them, and T already has at least 𝔠 countable models. That would make the Result equivalent to Vaught's conjecture for any countable theory, complete or not.
- **The hypothesis isn't used in a deep way.** Step 7 applies it directly to a single completion C. This is a reformulation, not a consequence.
- **Searches.** I searched for the conjecture and how it extends to incomplete theories. Wikipedia mentions "Variants of this conjecture have been formulated for incomplete theories", and the Kearnes notes give the "uncountably many ⇒ continuum many" form. I found no source spelling out the reduction from complete to incomplete theories, but the reduction is folklore-level.
- **Verdict:** not worth keeping.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Vaught conjecture – Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [Kearnes notes (Colorado)](https://math.colorado.edu/~kearnes/Teaching/Courses/S20/vaught2.pdf.gz)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
