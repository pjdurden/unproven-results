# Bombieri-Lang implies finitely many rational points on curves of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [011-bombieri-lang-implies-finitely-many-rational-points-on-curve-try2.lean](011-bombieri-lang-implies-finitely-many-rational-points-on-curve-try2.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type (in the sense of the frozen definition), whose underlying space is Noetherian. This holds automatically for proper K-schemes; it is assumed here so the topology is self-contained. Suppose X is a curve, meaning every irreducible closed subset of X other than X itself has at most one point. Then the set of K-rational points of X is **finite**.

This is the Mordell conjecture (Faltings' theorem) for curves of genus at least 2. Here it comes out of Bombieri-Lang, with no arithmetic input beyond it. Bombieri-Lang only says that rational points are not dense. The extra step is to turn "not dense" into "finite" using the one-dimensional, Noetherian topology of a curve.

## How it follows from the hypothesis
1. Apply the Hypothesis to `f`. The set `S` of K-rational points is not dense in X.
2. So the closure `Z` of `S` is a closed set different from all of X.
3. X is a Noetherian space, so the closed set `Z` is a finite union of closed irreducible sets `t` (`NoetherianSpace.exists_finite_set_isClosed_irreducible`).
4. Each such `t` lies inside `Z`, so `t` is not all of X. By the curve condition, each `t` has at most one point and is therefore finite.
5. A finite union of finite sets is finite, so `Z` is finite. `S` is contained in `Z`, so `S` is finite.

## Why the hypothesis is needed
Without Bombieri-Lang, nothing forces the rational points of a curve to be sparse. The projective line satisfies every topological condition used here, and it has infinitely many rational points. It is the general type condition, fed through the Hypothesis, that excludes this. Unconditionally, finiteness of rational points on curves of genus at least 2 is Faltings' theorem. That theorem is far outside Mathlib and may not be assumed. In the proof above, the only source of arithmetic is the non-density supplied by the Hypothesis. Everything else is Noetherian topology.

```lean
open AlgebraicGeometry CategoryTheory

/-- `X` is a curve: every irreducible closed subset other than `X` itself is at most a point. -/
def IsCurve (X : Scheme.{0}) : Prop :=
  ∀ Z : Set X, IsClosed Z → IsIrreducible Z → Z ≠ Set.univ → Z.Subsingleton

/-- A smooth proper curve of general type over a number field has finitely many rational points. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      IsCurve X → (rationalPoints f).Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean `Result`. Both cover a smooth, proper, integral K-scheme over a number field that is of general type (under the frozen definition), has a Noetherian underlying space, and is a curve in the stated topological sense. Both conclude that the rational points are finite. The extra lines in the English ("This is the Mordell conjecture", "holds automatically for proper K-schemes") are commentary and don't add to what is claimed. The English does claim that the frozen `IsGeneralType` on a curve means genus ≥ 2. That isn't checked, but it is offered as interpretation, not as part of the statement.
- **FROM_WILD:** NO. This is the curve case of Bombieri–Lang, and that case is a theorem: Faltings 1983, the Mordell conjecture. Calling the Result "conditional on Bombieri–Lang" is decoration, because the Result is true by known mathematics. The proof uses the hypothesis only as a special case: on a 1-dimensional Noetherian space, "not dense" and "finite" are the same thing, which is a textbook topology step. Nothing from the open, higher-dimensional part of Bombieri–Lang is used. Restricted to curves, the hypothesis already is the conclusion, just stated in slightly weaker topological language. The submission's own section "Why the hypothesis is needed" admits that the result is Faltings' theorem. Saying Faltings is "outside Mathlib" is about formalization, not about whether the mathematics is open.
- **NOVELTY:** KNOWN. Standard references describe Faltings' theorem as exactly the curve case of Bombieri–Lang, with "general type ⇔ genus ≥ 2" for curves. The interesting consequence named in the hypothesis's own entry is Caporaso–Harris–Mazur uniform bounds, and this submission does not prove them. It proves only plain finiteness, which Faltings already gives unconditionally.
- **Search:** "Bombieri-Lang conjecture curves case Faltings theorem Mordell special case" (standard mode).
- **Verdict:** Not worth keeping. It is a correct but trivial special case, and an unconditional theorem already covers it.

Sources:
- [Faltings's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Faltings%27s_theorem)
- [Faltings' theorem (Wikipedia)](https://en.wikipedia.org/wiki/Faltings%27_theorem)
- [Recent progress on the geometric Bombieri–Lang conjecture (arXiv 2607.02165)](https://arxiv.org/pdf/2607.02165)
- [La conjecture de Mordell: origines, approches, généralisations (arXiv 2110.00515)](https://arxiv.org/pdf/2110.00515)
- [Mordell conjecture (nLab)](https://ncatlab.org/nlab/show/Mordell%20conjecture)
