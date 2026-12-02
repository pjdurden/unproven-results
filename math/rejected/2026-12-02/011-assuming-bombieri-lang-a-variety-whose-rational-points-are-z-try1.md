# Assuming Bombieri-Lang, a variety whose rational points are Zariski dense cannot dominate a variety of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [011-assuming-bombieri-lang-a-variety-whose-rational-points-are-z-try1.lean](011-assuming-bombieri-lang-a-variety-whose-rational-points-are-z-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral, positive-dimensional K-variety of general type. Let Y be any K-scheme whose K-rational points are Zariski dense, and let g : Y → X be any K-morphism. Then g is not dominant: the image of g is not dense in X.

Put another way, a variety with Zariski-dense rational points never dominates a variety of general type. Y can be any scheme over K. It does not have to be smooth, proper, of general type, or of the same dimension as X. Without the hypothesis, this is known only for special kinds of Y, such as unirational ones. It is open, for example, when Y is an abelian variety of positive rank or a K3 surface with dense rational points.

## How it follows from the hypothesis
1. Assume g is dominant and the K-rational points of Y are dense. We show that the K-rational points of X are dense, which contradicts Bombieri-Lang for X.
2. A K-point of Y pushes forward to a K-point of X. If s : Spec K → Y is a section of the structure map of Y, then s followed by g is a section of the structure map of X. This uses associativity and the fact that g is compatible with both structure maps. The point s(p) is sent to the point (s ≫ g)(p) = g(s(p)). So the image under g of the rational points of Y lies inside the rational points of X.
3. g is continuous and has dense range. Such a map sends dense sets to dense sets, so the image of the rational points of Y is dense in X.
4. A set that contains a dense set is dense. So the rational points of X are dense, which contradicts the hypothesis.
5. The converse also holds. Take Y = X and g = the identity, which is dominant. The Result then gives back the hypothesis exactly, so the two statements are equivalent.

## Why the hypothesis is needed
The Result has a special case: take Y = X and g = the identity. In that case it says exactly that rational points on a variety of general type over a number field are not Zariski dense, which is the open Bombieri-Lang conjecture. So any proof of the Result alone would also prove Bombieri-Lang, which is why the proof below has to assume it.

```lean
open AlgebraicGeometry CategoryTheory

/-- A K-scheme with Zariski dense K-rational points admits no dominant K-morphism to a
smooth proper variety of general type over a number field K. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
      g ≫ f = fY → Dense (rationalPoints fY) → ¬ DenseRange (fun y : Y => g y)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The mathematical statement in the English matches the Lean `Result`. Y is any K-scheme. g is a K-morphism. If Y has dense K-points, g does not have dense range. But the English goes beyond the Lean in ways that are wrong:
  - It says that without the hypothesis the result "is known only for special kinds of Y, such as unirational ones."
  - It says the result "is open, for example, when Y is an abelian variety of positive rank or a K3 surface with dense rational points."

  Both claims are false. Ueno and Kawamata showed that anything an abelian variety dominates has Kodaira dimension 0 or less, so it is not of general type. Campana showed that varieties with κ=0, including K3 surfaces, are special. Special varieties cannot dominate a positive-dimensional variety of general type. So both of the "open" examples are theorems that do not need Bombieri–Lang. A summary that invents open problems does not match.
- **FROM_WILD.** The proof uses only two things. A K-point pushes forward to a K-point, and a continuous map with dense range sends dense sets to dense sets. The text itself says that taking Y = X and g = id recovers the hypothesis exactly, so `Result` is equivalent to `Hypothesis`. That makes it a restatement with some formal padding, not a real consequence. Since restatements count as NO, the answer is NO.
- **NOVELTY.** This is the standard way the conjecture gets used. Bombieri–Lang implies that a variety with dense (or potentially dense) rational points has no dominant map to a positive-dimensional variety of general type. This is the motivation for the "weakly special" conjecture of Hassett–Tschinkel and for Campana's "special" varieties. Note that the Lean allows Y to be any scheme, not just an integral one, but that only makes the statement more trivial.
- Searched: "Bombieri-Lang implies variety with dense rational points does not dominate variety of general type Campana special". Relevant sources:
  - [Weakly-special threefolds and non-density of rational points (arXiv 2310.09065)](https://arxiv.org/html/2310.09065v4)
  - [Weakly special varieties, Campana stacks, and Remarks on Orbifold Mordell (arXiv 2603.28745)](https://arxiv.org/pdf/2603.28745)
  - [Nonspecial varieties and generalised Lang–Vojta conjectures (Forum Math Sigma)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/55A67EE3E19F7F0C8FEA75C0685D8ED2/S2050509421000086a.pdf/nonspecial-varieties-and-generalised-lang-vojta-conjectures.pdf)
  - [Hyperbolicity and Specialness of Symmetric Powers (arXiv 2007.07572)](https://arxiv.org/pdf/2007.07572)
  - [arXiv 2603.06083](https://arxiv.org/pdf/2603.06083)
  - [arXiv 2611.00311](https://arxiv.org/pdf/2611.00311)
  - [Albanese maps and fundamental groups of varieties with many rational points over function fields (arXiv 2010.02913)](https://arxiv.org/pdf/2010.02913)
- **Verdict:** not worth keeping. It is a restatement of the hypothesis, it is already standard, and the English makes false claims about what is open.
