# Finiteness of rational points when all positive dimensional subvarieties dominate varieties of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [011-finiteness-of-rational-points-when-all-positive-dimensional-try1.lean](011-finiteness-of-rational-points-when-all-positive-dimensional-try1.lean)

## Result
Let K be a number field, X a K-scheme with Noetherian underlying space (for example any K-scheme of finite type, possibly singular, reducible or non-proper), and E any subset of X. Suppose every irreducible closed subset T of X that has more than one point and is not contained in E admits a dominant rational map to a smooth proper integral K-scheme of general type. This means that T is the image of a closed subscheme Z, and some open subscheme U of Z has a K-morphism with dense image to such a scheme. Then X has only finitely many rational points outside E.

The target may depend on T, and T itself may be singular or not of general type. With E empty, the conclusion is that X(K) is finite. For instance, if X is a product of curves of genus at least 2, every positive dimensional subvariety dominates one of the factors.

## How it follows from the hypothesis
1. (`liftClosed`, `liftOpen`) A K-point of X whose image lies in a closed subscheme Z factors through Z. The pullback of Z to Spec K is a surjective closed immersion onto a reduced scheme, hence an isomorphism. If its image lies in an open subscheme U of Z, it factors through U.
2. (`noDense`) Suppose the rational points of X lying in T are dense in T, and T rationally dominates W of general type. Every nonempty open O in W pulls back to a nonempty open of U, which is the trace on T of an open V of X. Density gives a rational point of X in V and T. By step 1 it lifts to U, and its image is a rational point of W in O. So the rational points of W are dense, contradicting the hypothesis.
3. (`noethStep`, `noethFinite`) Let S be a subset of a Noetherian space. A minimal closed set C with infinite S ∩ C is irreducible, has more than one point, and has S ∩ C dense in it. If no such C exists, well-founded induction on closed sets shows S is finite.
4. (`main`) Apply step 3 to S = X(K) minus E. The minimal C contains a point of S, so it is not contained in E. It therefore dominates a variety of general type, and step 2 gives a contradiction.

## Why the hypothesis is needed
The hypothesis is used in step 2, for each possible closure of an infinite family of rational points. Without it, nothing in the argument prevents the rational points of T, and hence of W, from being dense. Taking X to be a curve of genus at least 2 and E empty, the Result contains the finiteness theorem of Faltings. In higher dimension it covers cases of finiteness that are not known unconditionally. The Result is not an instance of the hypothesis: it upgrades non-density to finiteness, and X need not be smooth, proper, irreducible or of general type.

```lean
open AlgebraicGeometry CategoryTheory

/-- The subset `T` of the `K`-scheme `X` is the image of a closed subscheme `Z`, and some open
subscheme `U` of `Z` has a `K`-morphism with dense image to a smooth proper integral
`K`-scheme `W` of general type. -/
def DominatesGeneralType {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (T : Set X) : Prop :=
  ∃ (Z U W : Scheme.{0}) (i : Z ⟶ X) (j : U ⟶ Z) (g : U ⟶ W)
    (q : W ⟶ Spec (CommRingCat.of K)) (_ : AlgebraicGeometry.IsIntegral W),
    AlgebraicGeometry.IsClosedImmersion i ∧ Set.range i = T ∧
    AlgebraicGeometry.IsOpenImmersion j ∧ DenseRange g ∧ g ≫ q = j ≫ i ≫ f ∧
    AlgebraicGeometry.Smooth q ∧ AlgebraicGeometry.IsProper q ∧ IsGeneralType q

/-- If every irreducible closed subset with more than one point and not inside `E` rationally
dominates a variety of general type, then there are finitely many rational points outside `E`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)) (E : Set X),
    (∀ T : Set X, IsClosed T → IsIrreducible T → T.Nontrivial → ¬ T ⊆ E →
      DominatesGeneralType f T) →
    (rationalPoints f \ E).Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**MATCH.**
- The English says what Result says: K a number field, X any K-scheme with Noetherian underlying space, E arbitrary, the domination condition on irreducible closed T with more than one point and T ⊄ E, and the conclusion that (K-points \ E) is finite.
- The encoding holds up:
  - DenseRange into an integral, hence nonempty, W forces U to be nonempty.
  - Z may be non-reduced, which is harmless.
  - A K-point is determined by its image point, so finiteness of the point set is finiteness of X(K).
  - Regularity of pluriforms is tested at every stalk, using arbitrary u_i. On a smooth variety this gives the usual notion, and the condition on r encodes maximal Kodaira dimension with d > 0.
- The title's "all positive dimensional subvarieties" is loose for schemes not of finite type, but the body correctly says "more than one point".
- The side remarks are also correct (products of curves of genus ≥ 2, and the Faltings case).

**FROM_WILD.**
- The hypothesis is used at the point that matters. A minimal closed set containing infinitely many K-points outside E has dense K-points. Pushing them to W contradicts Bombieri-Lang, for a W of arbitrary dimension that depends on that closed set.
- Known theorems (Faltings for curves and for subvarieties of abelian varieties) do not give this. One case outside them is a surface of general type with trivial Albanese and no rational or elliptic curves.
- It is not a modelling artifact, since the general type condition is faithful and not vacuous. It is also not a literal instance, because it passes from non-density to finiteness on singular, reducible or non-proper X.
- Reservation: the derivation is very short (one pullback plus Noetherian induction). Abramovich says the GeM version is "directly" implied. I score it YES because the truth of Result really rests on the conjecture, not because the argument is deep.

**NOVELTY.** This is a folklore corollary, and both ingredients are explicit in print.
- D. Abramovich, "Lang's conjectures, Conjecture H, and uniformity", §1.2, https://arxiv.org/html/alg-geom/9505020
  - It defines a Lang variety as one that, over K̄, has a dominant rational map to a positive-dimensional variety of general type.
  - It defines a GeM variety as one with no subvarieties over K̄ that are not of general type.
  - It then states: "Note that the weak Lang conjecture directly implies that the rational points on a Lang variety over a number field are not Zariski dense, and that there are only finitely many rational points over a number field on a GeM variety."
  - §1.1 also says weak Lang plus the geometric conjecture implies strong Lang, which is the version with an exceptional set E.
- Result differs from this in two ways. It replaces "every subvariety is of general type" with "every subvariety is a Lang variety", which combines the two quoted facts under the same induction. It also allows an arbitrary set E and a Noetherian X, which are routine generalisations. I found no source stating this exact combined wording, but it adds nothing a referee would count as new.
- Other related sources, seen only as search excerpts:
  - Bresciani, "On the Bombieri-Lang Conjecture over finitely generated fields", https://arxiv.org/abs/2012.15765 (geometric Lang plus weak Lang over Q implies strong Bombieri-Lang).
  - https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture
  - Attempts to read https://arxiv.org/pdf/math/0701105 and https://arxiv.org/pdf/math/0412102 failed because the PDF text was unreadable, so I do not rely on them.
- Searches run:
  - Bombieri-Lang with finiteness when every subvariety is of general type, and Noetherian induction.
  - Weak Lang with "every subvariety dominates", exceptional sets and Mordellic varieties.
  - Bombieri-Lang with finiteness when all subvarieties dominate general type, including Caporaso-Harris-Mazur (extended search).
  - Weak implies strong Lang, special set, and Lang map.
