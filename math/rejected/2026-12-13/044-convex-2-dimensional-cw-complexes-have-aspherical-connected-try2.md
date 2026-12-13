# Convex 2-dimensional CW complexes have aspherical connected subcomplexes

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [044-convex-2-dimensional-cw-complexes-have-aspherical-connected-try2.lean](044-convex-2-dimensional-cw-complexes-have-aspherical-connected-try2.lean)

## Result
Let `V` be a real normed space and `C ⊆ V` a nonempty convex set with a CW structure that has no cells above dimension 2. Then every connected subcomplex `E` of `C` is aspherical: `π_n(E, e)` is trivial for all `n ≥ 2` and every basepoint `e ∈ E`.

Some examples of such subcomplexes:
- the boundary of a triangulated 2-simplex;
- the 1-skeleton of any triangulation of a convex polygon;
- any connected union of 2-cells and edges inside such a triangulation.

The Result says all of these have trivial higher homotopy groups. In particular it gives `π_n(S¹) = 0` for `n ≥ 2`. It also gives asphericity for every finite connected graph and every connected planar 2-complex that is a subcomplex of a convex cell structure.

## How it follows from the hypothesis
1. **Straight-line homotopy rel boundary (`lineHomotopy`).** Take `n ≥ 2`, a basepoint `y ∈ C`, and two maps `p, q : Iⁿ → C` that send `∂Iⁿ` to `y`. Define `H(t, x) = (1 - t)·p(x) + t·q(x)`.
   - Convexity keeps `H` inside `C`.
   - `H` is continuous, starts at `p` and ends at `q`.
   - On `∂Iⁿ` its value is `(1 - t)·y + t·y = y` for every `t`, so the boundary stays fixed throughout.
2. **Convex sets are aspherical (`convex_aspherical`).** By Step 1, any two representatives of `π_n(C, y)` are homotopic rel boundary. So the quotient `HomotopyGroup (Fin n) C y` is a subsingleton.
3. **Connectedness.** A nonempty convex set is connected (`Convex.isConnected`).
4. **Applying the conjecture.** `C` now meets every premise of Whitehead's conjecture: it has dimension at most 2, is connected, and is aspherical. So every connected subcomplex `E` is aspherical.

## Why the hypothesis is needed
Steps 1 to 3 only show that the ambient convex complex has trivial higher homotopy groups. Moving from `C` to a subcomplex `E` is exactly the step Whitehead's conjecture provides. Deleting cells from a convex complex produces spaces like circles, graphs and punctured disks. No formal reason makes their higher homotopy groups trivial, and nothing in Mathlib computes them.

Proving the Result directly would need covering-space theory to get `π_n(S¹) = 0`. It would also need asphericity of graphs and of subcomplexes of planar 2-complexes. None of this is in Mathlib. The derivation above replaces all of it with a single application of the conjecture.

The Result is also true by classical planar topology. A convex set with a 2-dimensional cell structure lies in a 2-dimensional affine plane, so its subcomplexes are planar. What is new here is the route of the derivation, not the statement.

```lean
open Topology Topology.RelCWComplex

/-- Every connected subcomplex of a nonempty convex set in a real normed space,
carrying a CW structure of dimension at most 2, is aspherical. -/
def Result : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (C : Set V) [CWComplex C],
    Convex ℝ C →
    C.Nonempty →
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean Result covers only subcomplexes of a convex CW complex of dimension ≤ 2, and the English prose claims more than that. A convex set that carries a CW structure of dimension ≤ 2 has covering dimension ≤ 2. A convex set whose affine dimension is k contains a k-simplex, so C sits inside a 2-dimensional affine plane, and the write-up itself says this. Every subcomplex E is therefore a planar set. The English then says the Result "gives asphericity for every finite connected graph". That is false as stated: non-planar graphs such as K₅ or K₃,₃ can never be subcomplexes of such a C. A 1-dimensional convex C is just a segment, so that case does not help either. The extra claim is not in the Result.
- **FROM_WILD fails.** The Result is a special case of known mathematics. Every subset of the plane is aspherical, and every 1-dimensional space is too (Cannon–Conner–Zastrow, Topology Appl. 2002; first complete proof by Zastrow). For CW subcomplexes of a planar 2-complex there is an easier classical argument. Whitehead's conjecture has long been known for planar (and more generally "nice") 2-complexes. The conjecture is used only once, in an instantiated way, on a convex ambient space whose asphericity is trivial. None of the hard part of the conjecture is involved. The admission that "what is new here is the route of the derivation, not the statement" confirms this: the hypothesis is a decorative replacement for results Mathlib lacks, not a source of truth.
- **NOVELTY: KNOWN.** Searched for "one-dimensional sets and planar sets are aspherical". The statement is classical and is subsumed by planar asphericity.
- Sources:
  - [MaRDI entry for Cannon–Conner–Zastrow, "One-dimensional sets and planar sets are aspherical"](https://portal.mardi4nfdi.de/wiki/Publication:1601642)
  - [Kent, arXiv 1702.05194 (cites CCZ and Zastrow)](https://arxiv.org/abs/1702.05194)
  - [Homotopy type of planar continua](https://ar5iv.labs.arxiv.org/html/1709.09211)
  - [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- Verdict: not worth keeping.
