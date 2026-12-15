# A ring homomorphism ℤ^X → ℤ that is not evaluation at any point

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [073-a-ring-homomorphism-x-that-is-not-evaluation-at-any-point-try1.lean](073-a-ring-homomorphism-x-that-is-not-evaluation-at-any-point-try1.lean)

## Result

There is a set X and a unital ring homomorphism φ from the ring ℤ^X of all functions X → ℤ (pointwise operations) to ℤ such that φ is not evaluation at any point: for every x in X there is a function f with φ(f) ≠ f(x).

For X finite or countable, and for every X one meets in ordinary mathematics, the only ring homomorphisms ℤ^X → ℤ are the evaluations f ↦ f(x). The result says this pattern breaks for some set.

## How it follows from the hypothesis

1. **Coding.** For each set X, build a structure with one binary relation E. Its elements are the points x of X and the pairs (f, n) with f : X → ℤ and n an integer. The relation is:
   - x E y iff x = y, for points;
   - x E (f, n) iff f(x) = n;
   - (f, n) E (f, n+1);
   - no other pairs are related.

   Points are exactly the elements with y E y.
2. **A proper class.** Take one such structure for each cardinal. If this class were set-sized, the disjoint union T of all the carriers would be a set, and every cardinal would be at most |T|. This contradicts Cantor's theorem at 2^|T|.
3. **Apply the hypothesis.** This gives an elementary embedding J from the structure of X to that of Y, where X and Y have different cardinalities. J maps points to points injectively. It is not onto the points of Y, since otherwise |X| = |Y|. Fix a point c of Y outside the image.
4. **Chains go to chains.** J sends non-points to non-points and preserves E. By induction over ℤ in both directions, J(f, n) = (F, s + n), where F and s depend only on f. Hence there is exactly one integer V(f) with c E J(f, V(f)), namely F(c) − s.
5. **Transfer.** Consider the first-order formula "every y with y E y, y E a and y E b satisfies y E d". If f(x) = n and g(x) = m always force h(x) = k, the formula holds at (f, n), (g, m), (h, k). It therefore holds at their images under J. Reading it at y = c shows that V(f) = n and V(g) = m imply V(h) = k.
6. **Ring homomorphism.** Take h = f + g and h = fg, with n = V(f) and m = V(g). Then V preserves sums and products. The same step gives V(0) = 0 and V(1) = 1.
7. **Not an evaluation.** Suppose V is evaluation at x, and let f be the indicator function of {x}. Then V(f) = 1, so c E J(f, 1). The formula of step 5 with a = b = (f, 1) and d = x says that every point where f equals 1 is x. Transferring it gives c = J(x), contradicting the choice of c.

## Why the hypothesis is needed

The result implies that a measurable cardinal exists, and ZFC cannot prove that if ZFC is consistent. This section is an informal argument and is not part of the Lean proof.

Given φ, let U be the family of sets A ⊆ X with φ(1_A) = 1. This is an ultrafilter, because φ(1_A) is an idempotent of ℤ and φ respects products and complements.

**U is countably complete.** Suppose X is partitioned into sets A_0, A_1, ..., none of them in U.
- Let N(x) = n for x in A_n, let m = φ(N), and put g = (N − m)² + 1_{A_m}. If m is negative, omit the last term.
- Then φ(g) = 0, while g ≥ 1 everywhere.
- By Lagrange's theorem, g − 1 is pointwise a sum of four squares, so φ(g) − 1 = φ(g − 1) ≥ 0. This is a contradiction.

**U is nonprincipal.** Suppose {x} is in U. Then f · 1_{x} = f(x) · 1_{x} gives φ(f) = f(x) for all f, so φ would be an evaluation.

A countably complete nonprincipal ultrafilter on a set yields a measurable cardinal. So the result cannot be obtained by a construction in ZFC alone. The hypothesis supplies the missing ingredient: an elementary embedding J whose image omits a point.

```lean
/-- There is a set `X` and a unital ring homomorphism from the ring of all integer valued
functions on `X` to the integers which is not evaluation at any point of `X`. -/
def Result : Prop :=
  ∃ (X : Type) (φ : (X → ℤ) →+* ℤ), ∀ x : X, ∃ f : X → ℤ, φ f ≠ f x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**MATCH.**
- `Result` says there are a set X and a unital ring homomorphism φ : (X → ℤ) →+* ℤ such that every x has some f with φ f ≠ f x. The headline claim says exactly this.
- "Set" correctly reads `X : Type`. The empty X is not a loophole, because the zero ring has no unital homomorphism to ℤ.
- The remarks on countable X and on measurable cardinals go beyond `Result`. The measurable-cardinal section is openly marked as informal and outside the Lean proof. The countable-X remark is background, not labelled that way, but it is true.

**FROM_WILD.**
- `Result` is equivalent to the existence of a measurable cardinal (in Lean, one inside `Type`).
  - Forward: A ↦ φ(1_A) gives a countably complete nonprincipal ultrafilter. I checked the sum-of-four-squares argument for this, and it holds.
  - Converse: given such an ultrafilter U, send f to the unique n with f⁻¹(n) ∈ U.
- So neither ZFC nor Lean's extra universes should prove `Result`, assuming consistency. It fails under V = L, for example, and V = L is compatible with inaccessible cardinals.
- The modelling does not make the hypothesis trivially true or false. It is Vopěnka's principle read over subclasses of `Type`, and it should hold if `Type` is interpreted as V_κ for a Vopěnka cardinal κ.
- The hypothesis is used substantively. It is applied to a genuine proper class, and the homomorphism is read off from a point missed by the resulting elementary embedding.
- Objection considered: the proof uses only one class, and `Result` is far weaker than Vopěnka's principle, since one measurable cardinal is enough. That makes it a weak consequence, not a restatement or a decorative use.

**NOVELTY.** I found no page stating this exact sentence, or this direct coding proof from Vopěnka's principle. However, the content is a short corollary of known results:
- **Homomorphisms ℤ^κ → ℤ.** Hom(ℤ^κ, ℤ) decomposes as a direct sum of Hom(ℤ^κ/D, ℤ) over the countably complete ultrafilters D (the Łoś–Eda circle of results). Nonprincipal D exist exactly from the first measurable cardinal upward. A nonprincipal D has ℤ^κ/D ≅ ℤ, which gives the non-evaluation ring homomorphism at once. Source: the [Rocky Mountain J. Math. 32(4) survey](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-32/issue-4/The-Affinity-of-Set-Theory-and-Abelian-Group-Theory/10.1216/rmjm/1181070012.pdf).
- **Homomorphisms on infinite products.** Bergman's papers treat the same ultrafilter and measurable-cardinal obstruction: [arXiv 1301.6383](https://arxiv.org/pdf/1301.6383) and [arXiv 0910.5181](https://arxiv.org/pdf/0910.5181).
- **Vopěnka's principle gives measurable cardinals.** It implies arbitrarily large ones. Even the weak form was already known to give a proper class of them: [Wilson, arXiv 1907.00284](https://arxiv.org/pdf/1907.00284). See also [nLab](https://ncatlab.org/nlab/show/Vopenka%27s+principle).

**Searches run (4).**
- Ring homomorphisms ℤ^X → ℤ, evaluations and measurable cardinals.
- Non-projection homomorphisms ℤ^I → ℤ on MathOverflow.
- Vopěnka's principle with C(X,ℤ) and N-compact or realcompact spaces.
- An extended search on ring homomorphisms ℤ^X → ℤ and countably complete ultrafilters.

**Limits of the check.** I relied on search summaries for these sources and did not read the full papers. My attempts to open arXiv 1301.6383 and a Leiden thesis on measurable cardinals returned no readable text. The KNOWN verdict also rests on the standard converse argument above.

**Worth keeping?** It is correct, honestly stated and a real use of the hypothesis. It is not new mathematics: it repackages "Vopěnka's principle implies a measurable cardinal". Its only possible novelty is the self-contained coding proof and the Lean formalization.
