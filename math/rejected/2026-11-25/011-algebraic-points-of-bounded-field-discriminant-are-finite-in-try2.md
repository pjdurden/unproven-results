# Algebraic points of bounded field discriminant are finite in number off an exceptional set, when positive dimensional subvarieties dominate varieties of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [011-algebraic-points-of-bounded-field-discriminant-are-finite-in-try2.lean](011-algebraic-points-of-bounded-field-discriminant-are-finite-in-try2.lean)

## Result
Let X be a ℚ-scheme whose base changes X_L to number fields L all have Noetherian underlying space (for instance, any X of finite type over ℚ). Let E be any subset of X. Assume that, for every number field L, every irreducible closed subset of X_L with more than one point and not lying over E rationally dominates a smooth proper integral L-variety of general type.

Then for every N, only finitely many points x of X outside E are images of F-points, where F runs over **all** number fields F ⊂ ℂ with |disc F| ≤ N. There is no bound on the degree of F.

So the discriminant of the field of definition behaves like a height with the Northcott property. For X of finite type, along any infinite sequence of distinct closed points outside E, the absolute discriminants of their residue fields tend to infinity. For example, if such an X has infinitely many quadratic points outside E, the discriminants of their quadratic fields must be unbounded.

## How it follows from the hypothesis
1. `exists_min`: in a Noetherian space, an infinite set S has an irreducible closed T such that S ∩ T is infinite and dense in T. Take T minimal among closed sets meeting S in an infinite set.
2. `lift_closed`, `lift_open`: a rational point whose image lies in a closed or open subscheme lifts to that subscheme. The closed case allows a non-reduced subscheme.
3. `finite_of_dom`: let Y be a Noetherian scheme over a number field L with infinitely many rational points outside E'. Apply step 1 to get T. By assumption an open U in a subscheme with image T maps densely to some W of general type. The rational points in T are dense in T, so they lift to a dense subset of U and map to a dense set of rational points of W. This contradicts Bombieri-Lang for W over L.
4. `spec_unique`, `finite_L`: all morphisms Spec L → Spec ℚ agree, so every morphism Spec L → X gives a rational point of X_L lying over the same point of X. Step 3 for X_L therefore gives finiteness of the points of X outside E coming from L.
5. `hermite`: Hermite's theorem, proved in Mathlib, gives finitely many F ⊂ ℂ with |disc F| ≤ N, in all degrees together. Taking the union over these fields finishes the proof.

## Why the hypothesis is needed
Hermite's theorem reduces the number of fields to finitely many but says nothing about points over any one field. For N = 1 and E empty, the result already contains finiteness of X(ℚ) for every X satisfying the condition. The varieties W may have any dimension, may have trivial Albanese variety, and may vary with the subvariety and with the field. Finiteness there is known for curves and for subvarieties of abelian varieties (Faltings), and it is open in general. The proof uses Bombieri-Lang over every number field of discriminant at most N, for a W that depends on the closure of the points.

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

/-- The morphism `Spec L ⟶ Spec ℚ` for a number field `L`. -/
def baseMap (L : Type) [Field L] [NumberField L] :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ L))

/-- Suppose that for every number field `L` the base change `X_L` is a Noetherian space in which
every irreducible closed subset with more than one point and not lying over `E` rationally
dominates a variety of general type over `L`. Then for each `N` only finitely many points of `X`
outside `E` are defined over some number field of absolute discriminant at most `N`. -/
def Result : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℚ)) (E : Set X),
    (∀ (L : Type) [Field L] [NumberField L],
      TopologicalSpace.NoetherianSpace ↥(Limits.pullback f (baseMap L)) ∧
      ∀ T : Set ↥(Limits.pullback f (baseMap L)),
        IsClosed T → IsIrreducible T → T.Nontrivial →
        ¬ T ⊆ (fun y => (Limits.pullback.fst f (baseMap L)) y) ⁻¹' E →
        DominatesGeneralType (Limits.pullback.snd f (baseMap L)) T) →
    ∀ N : ℕ, {x : X | x ∉ E ∧ ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField ↥F)
      (s : Spec (CommRingCat.of ↥F) ⟶ X),
        |NumberField.discr ↥F| ≤ (N : ℤ) ∧ x ∈ Set.range s}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.**
- The English follows the Lean: X is any ℚ-scheme, each X_L has Noetherian underlying space, and E is an arbitrary set. Every irreducible closed T with more than one point, not contained in the preimage of E, must rationally dominate a smooth proper integral W of general type over L.
- The quantifier over L includes every number field, and F ranges over all subfields of ℂ that are number fields with |disc F| ≤ N. There is no degree bound.
- The encoding of general type is sound. Since h ≠ 0 forces c ≠ 0, the pluriform condition is not vacuous. The index d equals the transcendence degree, and 0 < d rules out points.
- An empty U does not cheat, because DenseRange into a nonempty integral W forces U to be nonempty.
- The residue-field remark is a valid corollary: closed points of a finite-type ℚ-scheme have number field residue fields, which embed in ℂ. The quadratic-point remark follows from it.
- "Behaves like a height with the Northcott property" is loose, but the precise sentence after it makes it acceptable.

**FROM_WILD.** The hypothesis is logically needed, since N = 1 gives finiteness of X(ℚ) off E, which is open in general. I still answer NO, because the result is close to a restatement. This is a judgement call, and I resolve doubt as NO.
1. The assumption on X is made to fit. It demands that every candidate closure T of an infinite set of rational points dominates a general type W, and Bombieri-Lang is exactly the statement that this cannot happen. The proof applies the conjecture once to each T, lifts points and pushes them forward. This is the routine passage from weak Lang (not dense) to the finite form (finite off an exceptional set). It uses no fibre powers, no correlation theorem and no new geometry, unlike Caporaso–Harris–Mazur.
2. The discriminant layer is bookkeeping. By Hermite the fields with |disc| ≤ N form a finite list. So "finite for every N" is equivalent to "X(F) is finite off E for every number field F". That is the usual arithmetic hyperbolicity statement with a finite union added. The wild conjecture says nothing about how points vary across fields, and no uniformity in N or in degree is obtained.
3. The eye-catching part, that discriminants tend to infinity with unbounded degree, comes entirely from known mathematics (Hermite) applied to per-field finiteness. For curves of genus ≥ 2 the same conclusion is unconditional from Faltings plus Hermite.

**NOVELTY.** I found no source stating this exact combination (Lang-type finiteness for all points of bounded field discriminant, off a set E). The ingredients are standard, and an expert would regard the combination as an immediate corollary. I judged from search summaries and did not read the papers in full.

Searches:
- Bombieri-Lang with bounded discriminant, Hermite–Minkowski and Northcott: no match. Hits covered Hermite–Minkowski and Bombieri–Lang separately.
- Lang's conjecture, every subvariety of general type, pseudo-Mordellic and pseudo-arithmetically hyperbolic varieties: the per-field finiteness form is standard there. One source states that for X of general type there is a proper closed Z with (X−Z)(L) finite for every finite L/K.
- Discriminant of the field of definition on curves of genus ≥ 2, Faltings, Vojta: related results use Vojta's arithmetic discriminant d_a and height inequalities. No exact statement found.

Sources:
- [Hermite–Minkowski theorem](https://Www.Wikipedia.org/wiki/Hermite%E2%80%93Minkowski_theorem)
- [Bombieri–Lang conjecture](https://wikipedia.com/wiki/Bombieri%E2%80%93Lang_conjecture)
- [The arithmetic and the geometry of Kobayashi hyperbolicity](https://arxiv.org/pdf/math/0412102) (strong Lang form)
- [The Lang-Vojta conjectures on projective pseudo-hyperbolic varieties](https://arxiv.org/pdf/2002.11981)
- [Finiteness properties of pseudo-hyperbolic varieties](https://arxiv.org/pdf/1909.12187)
- [Counting algebraic points of bounded degree on curves](https://arxiv.org/pdf/2505.04219) (arithmetic discriminant inequality)
- [Vojta, On algebraic points on curves](https://www.numdam.org/item/CM_1991__78_1_29_0.pdf)
