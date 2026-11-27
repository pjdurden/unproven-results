# A two-valued countably additive probability measure on all subsets of some set, vanishing on points

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [073-a-two-valued-countably-additive-probability-measure-on-all-s-try1.lean](073-a-two-valued-countably-additive-probability-measure-on-all-s-try1.lean)

## Result
There is a set X and a function μ defined on **every** subset of X, with values only 0 and 1, such that μ(X) = 1, every single point has μ = 0, and μ is countably additive. This is a positive answer to the two-valued form of Ulam's measure problem, that is, a nonprincipal countably complete ultrafilter. The hypothesis speaks only of first-order embeddings between binary relations and mentions no measure, ultrafilter or countable operation.

## How it follows from the hypothesis
1. For a set X, build a binary-relation structure on (X × ℕ) ⊔ (X → ℕ). Points satisfy (x,a) R (x,b) iff a ≤ b, and a function f satisfies f R (x,a) iff f(x) = a. Nothing is related to a function.
2. Take one such structure for each cardinal. This class is not small: otherwise all the carriers would embed in one set W, and 2^|W| would be at most |W|.
3. The hypothesis gives an elementary embedding J between the structures of two sets X and Y of different cardinality.
4. Loops distinguish points from functions, so J sends functions f to functions F(f) on Y. It sends (x,0) to a point in a column φ(x). Incomparability is preserved, so φ is injective. The cardinalities differ, so some y0 lies outside the range of φ.
5. Using formulas for "least in its column" and "next in its column", induction on n shows that F sends the constant n to a function with value n at y0.
6. Put P(f) = F(f)(y0). Transferring "where f equals n, h equals m" shows: if f = n implies h = m pointwise, then P(f) = n implies P(h) = m.
7. Transferring a formula with parameter (x,0) shows that if P(1_{x}) = 1 then φ(x) = y0, which is impossible.
8. Let μ(S) = 1 iff P(1_S) = 1. Monotonicity and disjointness follow from step 6. For a countable union, encode the index of a set containing x as a single function to ℕ. Its P-value is a standard natural number, which picks out one member of the family with measure 1. Countable additivity follows.

## Why the hypothesis is needed
Such a measure yields a measurable cardinal, whose existence ZFC cannot prove if ZFC is consistent. Steps 1 and 2 are elementary. The embedding in step 3 between structures of different cardinality, with arbitrary functions to ℕ as elements, comes only from the hypothesis, and μ is read off from that embedding.

```lean
/-- Some set carries a countably additive, two-valued probability measure that is defined
on all of its subsets and vanishes on points. -/
def Result : Prop :=
  ∃ (X : Type) (μ : Set X → ℝ),
    μ Set.univ = 1 ∧
    (∀ x : X, μ ({x} : Set X) = 0) ∧
    (∀ S : Set X, μ S = 0 ∨ μ S = 1) ∧
    ∀ A : ℕ → Set X, (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      HasSum (fun i => μ (A i)) (μ (⋃ i, A i))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**Match.**
- `Result` gives a type X and a function μ on all subsets of X. It has μ(X) = 1, μ of each singleton 0, values only 0 or 1, and countable additivity over pairwise disjoint sequences. The Result section states exactly this.
- The "nonprincipal countably complete ultrafilter" gloss is an equivalent reformulation. {S : μ(S) = 1} is a nonprincipal ultrafilter closed under countable intersections.
- "Yields a measurable cardinal" appears only as commentary and is the standard consequence. It is not part of the Lean statement.
- X is in `Type` (universe 0), so "some set" is the right reading.

**Lean hypothesis.**
- `Small.{0}` on subtypes of `BinStr : Type 1` is a faithful rendering of "proper class" relative to universe 0. It quantifies over arbitrary subsets of `BinStr`, so it is the strong (second-order, Vopěnka-cardinal) form, not the first-order scheme.
- The clause A ≠ B is equality of structures, not isomorphism. This matches the usual formulation.
- The hypothesis has no evident degenerate truth or inconsistency. The proof's class has one structure per cardinality, so A ≠ B gives different cardinalities.

**From wild.**
- `Result` is not provable in ZFC, if ZFC is consistent. Lean's universes supply only inaccessibles, and these do not give a measurable cardinal. Modelling assumptions therefore do not yield it for free.
- The hypothesis is applied to one class, but that use is essential. The elementary embedding between structures of different cardinality is the only source of μ, and its elementarity is used throughout (preserving incomparability, standard naturals and implications between functions).
- `Result` is strictly weaker than the hypothesis and shares no vocabulary with it, so it is neither a restatement nor a special case.

**Novelty.** The result is classical, so there is no new mathematical content. At most the direct coding and its formalisation are new, and I did not search for prior Lean formalisations. I read search summaries only and did not open the full papers.
- nLab: Vopěnka's principle implies arbitrarily large measurable cardinals. https://ncatlab.org/nlab/show/Vopenka%27s+principle
- Wilson, "The large cardinal strength of Weak Vopěnka's Principle": the weak form already implies a proper class of measurable cardinals, attributed to earlier work. https://arxiv.org/pdf/1907.00284
- Search summary, source paper not identified: Adámek and Rosický proved that the weak principle implies a proper class of measurable cardinals.
- arXiv 2501.02693: Vopěnka's principle implies a supercompact cardinal, hence a measurable one, citing textbooks. https://arxiv.org/pdf/2501.02693
- Background: https://en.wikipedia.org/wiki/Vop%C4%9Bnka%27s_principle (the search returned a mirror of this page)

Searches:
1. "Vopěnka's principle implies existence of measurable cardinal proof elementary embedding rigid graphs class"
2. "Vopěnka's principle implies proper class of measurable extendible cardinals; countably complete ultrafilter two-valued measure from Vopenka's principle (Adámek Rosický, Jech)"
