# Vopenka's principle gives a countably complete nonprincipal ultrafilter

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [073-vopenka-s-principle-gives-a-countably-complete-nonprincipal-try2.lean](073-vopenka-s-principle-gives-a-countably-complete-nonprincipal-try2.lean)

## Result

Some type `X` (a set in the base universe) carries an ultrafilter `U` with two properties:
- `U` contains no singleton, so it is nonprincipal.
- For every function `g : X → ℕ`, some fibre `g⁻¹{n}` lies in `U`. Equivalently, `U` is closed under countable intersections.

If a set carries a countably complete nonprincipal ultrafilter, the least such set has measurable cardinality. So Result says that a measurable cardinal exists.

## How it follows from the hypothesis

1. **The structures.** For each type `W`, the structure `Car W = W ⊕ (ℕ × (W → ℕ))` has one binary relation `carRel`:
   - A point `y` is related to a marker `(n, g)` exactly when `g y = n`.
   - Every marker has a self-loop.
   - Each marker `(n, g)` points to the next one, `(n+1, g)`.
   - Points have no loops, so "being a point" can be defined.
2. **The class.** `bigClass` contains `Car κ.out` for every `κ : Cardinal.{0}`. Suppose it were small. Then its carrier cardinals are all bounded by their sum `b`, indexed through `Shrink`. But the member built from `2^b` has a carrier of size at least `2^b > b`, which contradicts Cantor's theorem.
3. **Applying the hypothesis.** It gives two different members, built from `κ ≠ μ`, and an elementary embedding `f` between them. Self-loops are preserved and reflected. So `f` sends points to points (this gives `jY`) and markers to markers.
4. **Fibres keep their index.** A first-order formula says "this marker has no other predecessor". It transfers, so `f(0, g) = (0, ĝ)` for some `ĝ`. Then by induction on `n`, using the successor edges and the injectivity of `f`, `f(n, g) = (n, ĝ)`.
5. **A point outside the image.** If `jY` hit every point, the two cardinals would be equal, and so would the two members. So some point `a` is not in the image of `jY`.
6. **Three properties transfer through `f`.** Each is a formula with one quantifier over points:
   - (P0) an empty fibre stays empty;
   - (P2) a fibre that contains the intersection of two other fibres still does;
   - (P4) a fibre that is contained in `{y}` stays contained in `{jY y}`.

   Evaluating each at `a` gives a property of the map `g ↦ ĝ(a)`.
7. **The filter.** Let `F = {S | ∃ g, g⁻¹{ĝ(a)} ⊆ S}`.
   - P2 with `Nat.pair` shows `F` is closed under intersections.
   - The indicator function of `S` shows `S ∈ F` or `Sᶜ ∈ F`.
   - P0 shows `∅ ∉ F`.

   So `F` is an ultrafilter.
8. **The two properties.** Every fibre `g⁻¹{ĝ(a)}` is in `U` by definition, which gives countable completeness. If `{y} ∈ U`, then P4 gives `a = jY y`, which contradicts step 5. So `U` is nonprincipal.

## Why the hypothesis is needed

Result says a measurable cardinal exists. If ZFC plus countably many inaccessibles is consistent, it cannot prove that, and Lean's type theory has about that strength. If κ is the least measurable cardinal, then V_κ satisfies that theory and has no measurable cardinal.

The hypothesis does the real work:
- It supplies an elementary embedding between structures with different carriers. A point outside the embedding's image gives nonprincipality.
- Elementarity is used for formulas with quantifiers (steps 4 and 6), not only for atomic facts.
- The standard copy of `ℕ` inside the structures gives countable completeness.

```lean
/-- Some set carries a nonprincipal ultrafilter on which every function to ℕ is
constant on a large set, i.e. a countably complete nonprincipal ultrafilter
(equivalently, a measurable cardinal exists). -/
def Result : Prop :=
  ∃ X : Type, ∃ U : Ultrafilter X, (∀ x : X, ({x} : Set X) ∉ U) ∧
    ∀ g : X → ℕ, ∃ n : ℕ, g ⁻¹' {n} ∈ U
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** For ultrafilters, "every g : X → ℕ is constant on some set in U" is the same as being countably complete (ω₁-complete). The condition "{x} ∉ U" is nonprincipality. So Result says what the English claims, which is that a measurable cardinal exists in Type 0. It claims nothing more.
- **The Lean version of the hypothesis is faithful.** "¬ Small.{0} S" over `Set BinStr : Type 1` treats a "proper class" as any collection of Type-0 structures of size at least the universe cardinal. That amounts to saying the Type-0 universe cardinal is a Vopěnka cardinal, where the classes are arbitrary subsets rather than definable ones. This is consistent relative to large cardinals, so it is neither trivially false nor vacuous. The condition "A ≠ B" with an embedding from A into B matches the standard "two distinct members" wording. The proof does not exploit isomorphic copies, because the members are built from distinct cardinals and are told apart by carrier size.
- **The hypothesis is used for real.** Result cannot be proved in Lean or ZFC on its own, since the least measurable κ gives V_κ, which has no measurables. The proof needs an embedding between structures of different sizes that is not surjective. It also uses elementarity for formulas with quantifiers, not just atomic ones. The hypothesis is not merely restated or instantiated.
- **Not worth keeping as new.** VP ⇒ (proper class of) extendible cardinals ⇒ measurable cardinals is textbook (Solovay–Reinhardt–Kanamori 1978; Kanamori, *The Higher Infinite* §24). Adámek–Rosický get a proper class of measurables even from the Weak Vopěnka Principle. Pulling an ultrafilter out of an elementary embedding and a point outside its image is the standard technique. Result is also far weaker than what VP is known to give: it asks for one measurable, while VP gives a stationary class of extendibles. It is also unrelated to the "If true" claim in the hypothesis entry, which is about full embeddings of Ord into graphs. What's worth keeping is the formalization, not the mathematics.
- **Searches.** One web search: "Vopěnka's principle implies existence of extendible cardinals measurable cardinals."

Sources:
- [Gitman–Hamkins, A model of the generic Vopěnka principle in which the ordinals are not Mahlo (arXiv 1706.00843)](https://arxiv.org/pdf/1706.00843)
- [Hamkins, The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme (arXiv 1606.03778)](https://arxiv.org/pdf/1606.03778)
- [Shulman, Set theory for category theory (arXiv 0810.1279)](https://arxiv.org/pdf/0810.1279)
- [The weak Vopěnka principle for definable classes of structures (JSL)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B95D82A33C8D715E042F24CE73CF2361/S0022481222000421a.pdf/the-weak-vopenka-principle-for-definable-classes-of-structures.pdf)
- [ar5iv 1908.09664](https://ar5iv.labs.arxiv.org/html/1908.09664)
- [Wikipedia: Vopěnka's principle](https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle)
