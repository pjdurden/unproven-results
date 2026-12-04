# Vaught's dichotomy extends to theories with countably many completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-extends-to-theories-with-countably-many-c-try2.lean](077-vaught-s-dichotomy-extends-to-theories-with-countably-many-c-try2.lean)

## Result
Take any first-order theory T in a countable language. T does not have to be complete. Suppose its countable models satisfy only countably many distinct complete theories. Then T has at most countably many countable models up to isomorphism, or exactly continuum many.

Vaught's conjecture only talks about complete theories. This result covers, for example, every theory with finitely many completions.

## How it follows from the hypothesis
1. For each countable model M of T, the sentences true in M form a complete theory Th(M), and T ⊆ Th(M). Let ι be the set of these theories. By assumption ι is countable.
2. Any countable model of Th(M) is also a model of T. This gives a map from the isomorphism classes of Th(M) to the isomorphism classes of T. The map does not change the carrier or the structure, so it is well defined.
3. This map is injective. The isomorphism relation is an equivalence, and equality in the quotient is decoded back into an isomorphism with a `Quot.lift` argument into `Prop`.
4. Combining these maps gives a function from Σ_{S∈ι} (classes of S) to (classes of T). It is surjective, because M itself, viewed as a model of Th(M), is sent back to the class of M.
5. Vaught's conjecture applies to each S ∈ ι, so each S has ≤ ℵ₀ or exactly 𝔠 classes.
6. Case A: every S ∈ ι has ≤ ℵ₀ classes. Then the sigma type is countable, and so is its surjective image, the classes of T.
7. Case B: some S₀ has 𝔠 classes. By step 3, the classes of T number at least 𝔠. By step 4, they number at most Σ_{ι} 𝔠 = ℵ₀·𝔠 = 𝔠. So there are exactly 𝔠.

## Why the hypothesis is needed
If T is complete, all its models satisfy the same sentences. So ι has at most one element, and the Result for T is exactly Vaught's conjecture for T. A proof of the Result without the hypothesis would therefore settle Vaught's conjecture, which is open. The theorem `reverse` checks this direction formally. The new content in the forward direction is that the conjecture passes from complete theories to unions of countably many of them: the classes are split by complete theory, and the 𝔠 case needs both the lower bound from injectivity and the upper bound ℵ₀·𝔠 = 𝔠.

```lean
open FirstOrder FirstOrder.Language in
/-- For any theory `T` (not necessarily complete) in a countable language whose countable
models satisfy only countably many distinct complete theories, the countable models of `T`
up to isomorphism number at most `ℵ₀` or exactly `𝔠`. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    (Set.range (fun M : CountableModel T => L.completeTheory M.1)).Countable →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says exactly what the Lean `Result` says. In both, T is any theory in a countable language, and the set {Th(M) : M a countable model of T} must be countable. The conclusion in both is that the number of isomorphism classes is ≤ ℵ₀ or = 𝔠. The English adds nothing beyond that. Lean's `ModelType` requires a nonempty carrier, which matches the usual convention.
- **FROM_WILD.** The hypothesis is used for real, but the reduction is routine textbook material and adds no mathematical content. Worse, the "countably many completions" assumption isn't needed at all:
  - In a countable language, the completions of T form a closed subset of Cantor space (the Stone space of T). By Cantor–Bendixson, a closed set there is either countable or has a perfect subset, so it has size 𝔠.
  - By downward Löwenheim–Skolem, every consistent completion has a countable model, and models of different completions are not isomorphic.
  - So if T has uncountably many completions, it already has 𝔠 countable models. The upper bound of 𝔠 always holds.
  - So "Vaught's conjecture for complete theories" implies "Vaught's conjecture for all countable theories" by a one-paragraph argument. This is why the conjecture is often stated without completeness: Wikipedia's version is for "a countable first-order theory", with Morley's ℵ₁/perfect-set version alongside it.
  - The Result is therefore a weakened special case of a folklore equivalent of the hypothesis. The "Why the hypothesis is needed" section only shows that T = complete gives back the hypothesis, which confirms it is just a restatement. The proof is the obvious split of models by their complete theory, plus ℵ₀·𝔠 = 𝔠.
- **Searches.** I ran one search: "Vaught's conjecture complete theory implies arbitrary countable theory number of completions perfect set". The sources state the conjecture for countable theories in general (Wikipedia), and Steel's and Morley's perfect-set forms. The reduction from complete theories to arbitrary ones is the standard Stone-space and perfect-set argument above.
- **Verdict:** discard. It's a trivial corollary that is already known in a stronger, hypothesis-free form.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Marker, Harrington/Vaught notes](https://www.math.uic.edu/~marker/harrington-vaught.pdf)
- [Laskowski, "Red herrings" (UMD)](https://www.math.umd.edu/~laskow/Pubs/redherringsaug2814.pdf)
- [Scott complexity survey, arXiv 2011.03923](https://arxiv.org/pdf/2011.03923)
