# Vaught's dichotomy for theories with countably many completions

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-theories-with-countably-many-completi-try1.lean](077-vaught-s-dichotomy-for-theories-with-countably-many-completi-try1.lean)

## Result
Let L be a countable first-order language and T an L-theory that need not be complete. Suppose there are complete theories S₀, S₁, S₂, … such that each Sₙ contains T and every countable model of T satisfies some Sₙ. In other words, T has at most countably many completions that are realized by countable models. Then the number of countable models of T, counted up to isomorphism, is either at most ℵ₀ or exactly 2^ℵ₀.

## How it follows from the hypothesis
1. Isomorphism of countable models is an equivalence relation (identity, inverse and composition of L-isomorphisms). This lets us use quotient exactness.
2. When T ⊆ Sₙ, every countable model of Sₙ is also a countable model of T on the same carrier. This gives a map from the isomorphism classes for Sₙ to the isomorphism classes for T. The map is well defined and injective, because isomorphism means the same thing on both sides.
3. These maps together give F : Σₙ Classes(Sₙ) → Classes(T). F is surjective: a countable model N of T satisfies some Sₙ, so N is a countable model of Sₙ, and F sends its class back to the class of N.
4. Apply the hypothesis (Vaught's conjecture) to each complete Sₙ: #Classes(Sₙ) ≤ ℵ₀ or #Classes(Sₙ) = 𝔠. In either case #Classes(Sₙ) ≤ 𝔠.
5. Case 1: every Classes(Sₙ) is countable. A countable sigma type of countable types is countable, and F is onto, so Classes(T) is countable.
6. Case 2: some Classes(Sₙ₀) is uncountable. By step 4 it has size exactly 𝔠, and the injection from step 2 gives 𝔠 ≤ #Classes(T). The surjection F gives #Classes(T) ≤ Σₙ #Classes(Sₙ) ≤ Σₙ 𝔠 = ℵ₀·𝔠 = 𝔠. So #Classes(T) = 𝔠.

## Why the hypothesis is needed
Take Sₙ = T for every n. Then the Result is exactly Vaught's conjecture for the complete theory T (this is the `reverse` theorem below). So the Result is equivalent to the hypothesis, and it cannot be proved without it.

Without Vaught's conjecture, each completion's model count could lie strictly between ℵ₀ and 𝔠. Gluing countably many completions together could then also give such a count. The hypothesis is what rules this out for every completion, and the counting argument in steps 5 and 6 carries the dichotomy over to T.

```lean
open FirstOrder FirstOrder.Language in
/-- Vaught's dichotomy for a possibly incomplete theory whose countable models are
covered by countably many complete extensions. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (S : ℕ → L.Theory),
    (∀ n, (S n).IsComplete) → (∀ n, T ⊆ S n) →
    (∀ M : CountableModel T, ∃ n, (M.1 : Type) ⊨ S n) →
      Cardinal.mk (CountableModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (CountableModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says, no more and no less. T can be incomplete. There are countably many complete Sₙ, each containing T. Every countable model of T (carrier in `Type 0`, finite models included) satisfies some Sₙ. The conclusion is #iso-classes ≤ ℵ₀ or = 𝔠.
- **Not from the wild part.** `Result` is a repackaging of the hypothesis that is equivalent to it. The write-up admits this: taking Sₙ = T for every n gives back `Hypothesis` exactly. Going from the hypothesis to `Result` is plain cardinal arithmetic: a countable union of sets of size ≤ 𝔠 has size ≤ 𝔠 (ℵ₀·𝔠 = 𝔠), and Classes(Sₙ) injects into Classes(T). The hypothesis is applied to each Sₙ and the pieces are glued with a countable sum. No new mathematics depends on Vaught's conjecture here. It is the conjecture itself with bookkeeping added.
- **Even the countable-completions condition is unnecessary.** Every completion of a countable theory has a countable model by Löwenheim–Skolem. The completions of T form a closed subset of the Stone space (Cantor space), so there are either countably many or exactly 2^ℵ₀ of them (Cantor–Bendixson / perfect set theorem). Distinct completions have non-isomorphic models. So with 2^ℵ₀ completions, T already has 𝔠 classes, and the general claim for any countable T follows from Vaught's conjecture for complete theories without the Sₙ assumption. That is why the conjecture is stated only for complete theories, and why this extension counts as folklore.
- **Novelty.** One web search ("Vaught's conjecture incomplete theory countably many completions equivalent") returned only the standard statement of the conjecture: Wikipedia, Kearnes' lecture notes, and Marker's notes on infinitary logic. None of them states this reduction explicitly. I'm marking it KNOWN because it follows immediately from standard model theory, not because a source spells it out.
- **Verdict:** not worth keeping. It is the hypothesis restated, plus a trivial counting step.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [Kearnes, notes on Vaught's conjecture](https://math.colorado.edu/~kearnes/Teaching/Courses/S24/vaught2.pdf)
- [Marker, infinitary logic notes](https://logic.amu.edu.pl/images/1/1f/Markerinfinitary5.pdf)
