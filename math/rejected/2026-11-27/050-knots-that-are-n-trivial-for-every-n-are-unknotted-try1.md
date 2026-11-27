# Knots that are n-trivial for every n are unknotted

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [050-knots-that-are-n-trivial-for-every-n-are-unknotted-try1.lean](050-knots-that-are-n-trivial-for-every-n-are-unknotted-try1.lean)

## Result
Following Ohyama, call a knot diagram **n-trivial** if it has n pairwise disjoint, nonempty sets of crossings G₁,…,Gₙ with this property: changing all the crossings in any nonempty union of the Gᵢ gives a diagram of the unknot. Call a knot n-trivial if some diagram of it is n-trivial.

**Result.** A knot that is n-trivial for every n is the unknot.

In the Lean statement, diagrams are closed braid words. "Same knot" is the Markov equivalence `Isotopic` from the frozen statement. A sub-collection of the groups is a sublist of the list of groups.

Ohyama showed that nontrivial n-trivial knots exist for each single n. Whether some nontrivial knot is n-trivial for all n at once is an open question.

## How it follows from the hypothesis
1. **Changing crossings keeps a knot a knot.** `flipAt` does not change the strand index of any letter. So it preserves `Valid` and `strandPerm`, and therefore `IsKnotWord` (`flipAt_fst`, `strandPerm_flip`, `knot_flip`). Changing the crossings in R and then in T is the same as changing the crossings in R ∆ T (`flipAt_flipAt`).
2. **Finite type as a vanishing condition.** Fix an invariant v of order ≤ m and a braid word q. Put f(X) = v(q with the crossings in X changed). Step 1 lets us apply `IsFiniteType` at every word "q with R changed". So for every base set R and every set S of m+1 crossings, Σ_{T⊆S} (−1)^{|T|} f(R ∆ T) = 0 (`VanishOn`).
3. **From single crossings to groups of crossings.** Write Δ_G f(X) = f(X) − f(X ∆ G). Order k+1 vanishing for f on U gives order k vanishing for Δ_G f on U \ G. For a single crossing this is `Finset.sum_powerset_insert` (`vanish_single`). For a larger group, induct on G using the telescoping identity Δ_{G∪{a}} f = Δ_a f + (Δ_G f shifted by {a}) (`vanish_group`).
4. **The alternating sum over groups vanishes.** Define the iterated difference `alt f [G₁,…,G_k] = Δ_{G_k}⋯Δ_{G₁} f`. Induction on the list using step 3 shows that `alt` vanishes when there are m+1 pairwise disjoint groups (`alt_zero`).
5. **Evaluating at an n-trivial diagram.** Since the groups are disjoint, symmetric difference over a sub-collection equals its union (`foldr_sd`). Subtracting the constant c = v(unknot) does not change the iterated difference (`alt_const_shift`). Now suppose every nonempty sub-collection gives the unknot, so v takes the value c there. Then the iterated difference evaluated at ∅ equals f(∅) − c (`alt_eval`). With step 4 this gives v(q) = v(unknot) (`key`).
6. **Conclusion.** Let p be n-trivial for all n, let v be any invariant, and suppose v has order ≤ m. Take a diagram q of p that is (m+1)-trivial. Isotopy invariance gives v(p) = v(q), and step 5 gives v(q) = v(unknot). So every finite type invariant agrees on p and the unknot, and the Hypothesis gives that p is isotopic to the unknot.

## Why the hypothesis is needed
Steps 1 to 5 hold unconditionally. They are Ohyama's observation that an n-trivial knot has the same finite type invariants as the unknot up to order n−1. Getting from "all finite type invariants agree with the unknot's" to "is the unknot" is exactly the open question of whether Vassiliev invariants detect the unknot.

No other route is known. Ohyama's question asks whether a nontrivial knot can be n-trivial for all n, and it is still open. Every known obstruction to n-triviality comes from finite type invariants, and each of those vanishes once n is large.

```lean
/-- The unknot: the closure of the empty braid on one strand. -/
def unknot : ℕ × BWord := (1, [])

/-- Ohyama's n-triviality for a braid diagram: `n` pairwise disjoint nonempty groups of
crossings such that changing the crossings in any nonempty union of groups gives the unknot. -/
def NTrivial (n : ℕ) (p : ℕ × BWord) : Prop :=
  ∃ Gs : List (Finset ℕ), Gs.length = n ∧ Gs.Pairwise Disjoint ∧
    (∀ G ∈ Gs, G.Nonempty) ∧
    (∀ G ∈ Gs, ∀ j ∈ G, j < p.2.length) ∧
    ∀ Is : List (Finset ℕ), Is.Sublist Gs → Is ≠ [] →
      Isotopic (p.1, flipAt (Is.foldr (· ∪ ·) ∅) p.2) unknot

/-- A knot which, for every `n`, has an n-trivial diagram, is the unknot. -/
def Result : Prop :=
  ∀ p : ℕ × BWord, IsKnotWord p →
    (∀ n : ℕ, ∃ q : ℕ × BWord, IsKnotWord q ∧ Isotopic p q ∧ NTrivial n q) →
    Isotopic p unknot
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches `Result`. Ohyama's groups are a pairwise-disjoint list of nonempty crossing sets. Changing the crossings in any nonempty sub-collection must give the unknot. The phrase "for every n, some diagram isotopic to p is n-trivial" is the Lean quantifier ∀n ∃q. The write-up says openly that Lean only uses closed-braid diagrams. That costs little. Vogel/Yamada braiding uses only Reidemeister II moves between Seifert circles. Those moves don't touch the existing crossings and still work after crossings are changed, so an n-trivial diagram gives an n-trivial braid diagram.
- **From the wild part: no.** The result is the old corollary "if Vassiliev invariants detect the unknot, then no nontrivial knot is n-trivial for all n". It only uses the hypothesis with q fixed as the unknot. That is unknot detection, which is a special case of the hypothesis. It isn't even weaker than unknot detection. By Goussarov's theorem, a knot is n-trivial exactly when it agrees with the unknot on all invariants of order ≤ n−1. So "n-trivial for all n ⇒ unknot" is *equivalent* to "Vassiliev invariants detect the unknot". The Lean proof is the easy half (Ohyama's direction) followed by that single specialisation of the hypothesis. The write-up's own "Why the hypothesis is needed" section admits this. Nothing beyond the unknot case of the hypothesis is used.
- **Novelty: known.** Howards–Luecke, "Strongly n-trivial knots" (math/0004183), state outright that the question "is the unknot the only knot that is n-trivial for all n?" is equivalent to Vassiliev invariants detecting the unknot. Conant's thesis also discusses n-triviality alongside the open question of whether finite type invariants detect knotting. A search for Ohyama n-triviality together with unknot detection found the equivalence in standard literature. The Lean formalisation is careful, but the content is folklore. Not worth keeping as a new consequence.

Sources:
- [Howards–Luecke, Strongly n-trivial knots (arXiv math/0004183)](https://arxiv.org/pdf/math/0004183)
- [ar5iv version](https://ar5iv.arxiv.org/html/math/0004183)
- [Conant thesis](https://web.math.utk.edu/~jconant/newthesis.pdf)
- [On n-trivialities… (arXiv 2008.02750)](https://arxiv.org/pdf/2008.02750)
- [arXiv math/9807161](https://arxiv.org/pdf/math.GT/9807161)
- [arXiv 2606.22410](https://arxiv.org/pdf/2606.22410)
