# Vaught's dichotomy extends from complete theories to all countable theories

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-extends-from-complete-theories-to-all-cou-try2.lean](077-vaught-s-dichotomy-extends-from-complete-theories-to-all-cou-try2.lean)

## Result

Let T be any first-order theory in a countable language. T does not have to be complete, or even consistent. Count the countable models of T up to isomorphism. There are either at most countably many of them or exactly continuum many.

## How it follows from the hypothesis

Write Q(T) for the set of isomorphism classes of countable models of T.

1. **Each class gets a 0/1 vector.** For each class q, pick a representative M (`vcRep`). The vector χ(q) sends a sentence φ to 1 if M ⊨ φ and to 0 otherwise (`vcChi`). Isomorphic models satisfy the same sentences, so χ(q) does not depend on which M was picked (`vc_chi_eq_of_rel`).
2. **The set G of possible vectors.** G is the set of maps f from sentences to ℕ that satisfy four conditions (`vcGood`):
   - f(φ) = 1 for every φ in T;
   - f(φ) ≤ 1 for every φ;
   - f(¬φ) = 1 − f(φ);
   - every finite set of sentences on which f equals 1 is satisfiable.

   Every χ(q) lies in G (`vc_chi_mem`). Each condition defines a closed set, so G is closed in ℕ^Sentences (`vc_isClosed_good`). There are only countably many sentences (`vc_countable_sentence`), so this space is Polish.
3. **Every f in G comes from a countable model of T** (`vc_exists_model_of_mem`). The sentences on which f equals 1 form a finitely satisfiable set, so by compactness they have a model. If that model is infinite, downward Löwenheim–Skolem gives one of size ℵ₀. The resulting countable model satisfies T, and its vector is exactly f.
4. **The theory of each f in G is complete** (`vc_thy_complete`). Let Th(f) be the set of sentences on which f equals 1. Th(f) is satisfiable by step 3, and for every φ it contains φ or ¬φ. So the hypothesis applies: Q(Th(f)) is either countable or of size continuum.
5. **Fibres.** The fibre over f is the set of classes q with χ(q) = f.
   - The fibre over f injects into Q(Th(f)) (`vc_card_fib_le`).
   - Q(Th(f)) injects into Q(T) (`vc_card_thy_le`).
   - The map q ↦ (χ(q), q) injects Q(T) into the disjoint union of all the fibres (`vcToSig`, `vc_toSig_inj`).
6. **Upper bound** (`vc_upper`). G has at most continuum many points (`vc_card_good_le`). By the hypothesis, each fibre also has at most continuum many points. Since 𝔠·𝔠 = 𝔠, Q(T) has at most continuum many points.
7. **Case: G is uncountable** (`vc_perfect_case`). The perfect set theorem for closed subsets of Polish spaces gives a continuous injection from Cantor space into G. Step 3 turns this into an injection from Cantor space into Q(T). With step 6, Q(T) has exactly continuum many points.
8. **Case: G is countable.**
   - If every Q(Th(f)) is countable, then Q(T) is a countable union of countable sets, so it is countable (`vc_countable_case`).
   - Otherwise, by the hypothesis some Q(Th(f)) has size continuum. It injects into Q(T) by step 5, and step 6 gives the upper bound, so Q(T) has exactly continuum many points.

## Why the hypothesis is needed

For a complete theory T, Result says the same thing as Vaught's conjecture, which is open. So Result cannot be proved without the hypothesis. `reverse` shows that the two statements are equivalent.

The hypothesis is used in two places:
- **Upper bound:** each fibre has at most continuum many points.
- **Lower bound:** if one completion has continuum many models, then T has continuum many models.

An incomplete theory can have uncountably many completions, and its countable models are spread across them. Getting the dichotomy for the total count needs compactness, Löwenheim–Skolem and the perfect set theorem, applied to the closed set G of completions that countable models realise.

```lean
open FirstOrder FirstOrder.Language in
/-- Vaught's dichotomy for an arbitrary, possibly incomplete, theory in a countable
language: the number of countable models up to isomorphism is either at most
countable or exactly the continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what Result says. Countable models of any theory T in a countable language, counted up to isomorphism, number either at most ℵ₀ or exactly 𝔠. The English is right that T may be inconsistent: then there are zero models, which is ≤ ℵ₀. One small point: Mathlib's `ModelType` requires a nonempty carrier, so empty structures are not counted. That is the usual convention and changes nothing.
- **FROM_WILD: NO.** The hypothesis is used substantively in the proof. But Result is just Vaught's conjecture restated in a slightly more general form. Complete theories are a special case of Result, and the claim itself notes that `reverse` proves the two statements equivalent. Under the rubric, a restatement or an equivalent form does not count. The reduction is also routine:
  - The space of completions realised by countable models is closed and Polish.
  - The perfect set theorem says this space is either countable or has size 𝔠.
  - A countable union of countable sets is countable, and 𝔠·𝔠 = 𝔠.

  Nothing beyond that is gained from the wild part of the hypothesis. Logicians already state the conjecture for arbitrary countable theories, and even for L_{ω₁,ω} sentences, which include incomplete first-order theories as a special case. Its equivalence with the complete-theory version is folklore. It is also a special case of the known result that the general form (Vaught's conjecture for L_{ω₁,ω} sentences) is equivalent to the topological Vaught conjecture for Polish group actions.
- **NOVELTY: KNOWN.** I ran one web search. It found only the complete-theory statement, but Wikipedia and the Encyclopedia of Math describe the L_{ω₁,ω} extension and Morley's ℵ₀ / ℵ₁ / 2^ℵ₀ trichotomy. The equivalence for incomplete theories is standard folklore that follows from Morley's analysis plus the perfect set theorem. I did not find a paper stating it as a theorem of its own, but that is because it is treated as too routine to state, not because it is new.
- **Verdict:** not worth keeping. It is a mild, equivalent reformulation of the hypothesis.

Sources:
- [Vaught conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Vaught conjecture (Encyclopedia of Math)](https://encyclopediaofmath.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
