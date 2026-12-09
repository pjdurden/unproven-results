# Vaught's dichotomy for theories whose countable models have only countably many complete theories

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-theories-whose-countable-models-have-try2.lean](077-vaught-s-dichotomy-for-theories-whose-countable-models-have-try2.lean)

## Result
Let L be a countable first-order language and T any L-theory. T does not need to be complete or even consistent. Suppose the countable models of T satisfy only countably many distinct complete theories, so they fall into countably many elementary-equivalence classes. Then the number of countable models of T, counted up to isomorphism, is either at most ℵ₀ or exactly 2^ℵ₀.

Every complete theory satisfies the side condition, because all its models have the same complete theory. So this statement extends Vaught's dichotomy from complete theories to this larger class of theories. In particular it covers every theory with only countably many completions.

## How it follows from the hypothesis
1. Isomorphism of countable models is an equivalence relation, by `Equiv.refl`, `symm` and `comp`. So two classes `[M]` and `[N]` are equal exactly when M ≅ N.
2. Let S = {Th(M) : M a countable model of T}. Each C in S is Th(M) for some nonempty structure M, so C is complete. Also T ⊆ C.
3. Suppose T ⊆ C. Then a countable model of C is also a countable model of T, on the same underlying structure. This gives a well-defined map on classes, ι_C : classes(C) → classes(T). The map is injective because isomorphism is checked on the same structures (step 1).
4. The map (C ∈ S, c ∈ classes(C)) ↦ ι_C(c) is a surjection from Σ_{C∈S} classes(C) onto classes(T). The index set is lifted to `ULift (thys T)` so that all the types live in one universe. To see surjectivity, take a class x and a representative M. Viewing M as a model of Th(M), the map ι_{Th(M)} sends its class back to [M] = x.
5. Each C in S is complete, so by the hypothesis #classes(C) ≤ ℵ₀ or #classes(C) = 𝔠.
6. Case: every fiber is countable. Then Σ_{C∈S} classes(C) is a countable sum of countable sets. Its surjective image classes(T) is therefore countable.
7. Case: some fiber has size 𝔠. The injection from step 3 gives 𝔠 ≤ #classes(T). In the other direction, step 5 gives #classes(C) ≤ 𝔠 for every C, so #classes(T) ≤ Σ_{C∈S} #classes(C) ≤ #S · 𝔠 ≤ ℵ₀ · 𝔠 = 𝔠. Together these give #classes(T) = 𝔠.
8. Conversely, the Result implies the hypothesis. If T is complete, `IsComplete.realize_sentence_iff` shows that all models of T have the same complete theory. So S has at most one element and is countable.

## Why the hypothesis is needed
The case where T is complete is exactly Vaught's conjecture (step 8, proved below as `reverse`). So the Result is equivalent to the open conjecture and cannot be proved without it.

The forward direction also needs model theory beyond the conjecture itself. The countable models of T are split into elementary-equivalence classes. Each class is identified with the countable models of a complete theory, and the hypothesis is applied to every class. In the second case the hypothesis is used again to bound each part by 𝔠, and that is what makes the total exactly 𝔠 instead of just uncountable.

```lean
open FirstOrder FirstOrder.Language in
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
NOTES: This is the open conjecture extended to incomplete theories by a routine argument. It isn't worth keeping.

**1. MATCH.** The Lean `Result` asks for countably many complete theories Th(M) across the countable models of T, and concludes that the number of isomorphism classes is ≤ ℵ₀ or exactly 𝔠. The English says the same thing. The extra claims in the English are also right: T can be incomplete or inconsistent (no models gives 0 ≤ ℵ₀), and complete theories satisfy the side condition. Nothing in the English goes beyond the Lean.

**2. FROM_WILD: NO.**
- **It is a restatement.** By the claimant's own step 8, `Result` is equivalent to `Hypothesis`, and the complete case is exactly Vaught's conjecture. The rule says to answer NO for a restatement.
- **The step from the conjecture is routine.** It splits T's countable models by complete theory and applies the hypothesis to each one, then uses a countable union of countable sets (ℵ₀·𝔠 = 𝔠). The model theory involved is that Th(M) is complete and that models of Th(M) are models of T. A textbook exercise covers this.
- **Even the side condition is unnecessary.** Every consistent complete theory in a countable language has a countable model (downward Löwenheim–Skolem). So the completions of T that have models form a closed subset of the Stone space, which is either countable or of size 2^ℵ₀. If it has size 2^ℵ₀, those completions give 2^ℵ₀ pairwise non-isomorphic countable models, and T has at most 2^ℵ₀ in total. So the conjecture already implies the dichotomy for every countable theory, with no countability hypothesis. That is why the literature treats Vaught's conjecture for complete and arbitrary countable theories as interchangeable. `Result` proves a weaker version of that standard fact.

**3. NOVELTY: KNOWN.** My search ("Vaught conjecture incomplete theory equivalent complete theories countably many completions") found nothing that states this particular variant. It still counts as known: reducing incomplete theories to their completions is standard, and the Stone-space argument above gives a stronger result with an equally short proof. Related standard results (Morley: if T has more than ℵ₀ and fewer than 2^ℵ₀ countable models, it has exactly ℵ₁; the conjecture is still open) are in the sources below.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Kearnes, Vaught notes (CU Boulder)](https://math.colorado.edu/~kearnes/Teaching/Courses/S20/vaught2.pdf.gz)
- [Laskowski, "Red herrings" (UMD)](https://www.math.umd.edu/~laskow/Pubs/redherringsaug2814.pdf)
- [An instance of Vaught's conjecture using algebraic logic (arXiv 1304.0883)](https://arxiv.org/pdf/1304.0883)
- [Scott complexity survey (arXiv 2011.03923)](https://arxiv.org/pdf/2011.03923)
