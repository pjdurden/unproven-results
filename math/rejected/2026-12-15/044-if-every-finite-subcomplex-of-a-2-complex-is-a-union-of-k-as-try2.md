# If every finite subcomplex of a 2-complex is a union of k aspherical subcomplexes, so is the whole complex, with no 2-cell used twice

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [044-if-every-finite-subcomplex-of-a-2-complex-is-a-union-of-k-as-try2.lean](044-if-every-finite-subcomplex-of-a-2-complex-is-a-union-of-k-as-try2.lean)

## Result

Let C be a CW complex of dimension at most 2, possibly infinite, with no connectedness or asphericity assumed. Fix a natural number k. Suppose every subcomplex of C with finitely many cells is a union of k aspherical subcomplexes, which may overlap and may depend on the finite piece. Then C itself is a union of k aspherical subcomplexes G_1, ..., G_k, and these can be chosen so that no 2-cell lies in two of them.

"Aspherical" means that π_n vanishes for all n ≥ 2 at every basepoint. Connectedness is not part of the definition.

This is a de Bruijn-Erdős type compactness theorem, with "aspherical" in the role of "independent". It has two parts:

- **Finite to infinite:** the covers of the finite pieces need not be compatible with each other, yet a global cover by the same number k exists.
- **Overlapping to disjoint:** a cover whose members share 2-cells can be replaced by one that distributes the 2-cells among k classes. This already has content for finite C.

The number k is a real constraint. By Ramsey's theorem for triples, any cover of the 2-skeleton of a large simplex by k subcomplexes has a member containing the boundary of a tetrahedron. A subcomplex of dimension at most 2 containing that 2-sphere is not aspherical.

## How it follows from the hypothesis

1. **Concrete form of asphericity** (`kills_of_aspherical`, `aspherical_of_kills`). Vanishing of π_n for a subset A of X is rewritten as a statement about maps of cubes into X with image in A, and homotopies that stay in A.
2. **Subcomplexes as saturated sets** (`Sat`, `sat_of_full`, `sat_component`). Subcomplexes correspond to closed subsets of C that contain every open cell they meet. Connected components and intersections of such sets are again of this kind.
3. **Use of the wild claim** (`connected_step`, `heredity`). Let W ⊆ G be subcomplexes of C with G aspherical, neither assumed connected. The component of G at a point is a connected aspherical 2-complex, and the component of W at that point is a connected subcomplex of it. The hypothesis makes the latter aspherical, so W is aspherical.
4. **Finite hulls** (`closedCell_finite`, `hull`, `hull_set`). Every finite set s of cells lies in a finite subcomplex. The assumption then gives aspherical subcomplexes G(s,1), ..., G(s,k) covering s.
5. **Limit cover** (in `main`). Take an ultrafilter on the finite sets of cells that contains all the sets {s : s ⊇ s₀}. Put a cell in T_i when it belongs to G(s,i) for almost all s. Each T_i spans a subcomplex, and the T_i cover C.
6. **The limit classes are aspherical** (`compact_finite_cells`, then `main`). Two n-loops in T_i have compact image, which meets finitely many open cells, so the image lies in G(s,i) for some s. The intersection of T_i with G(s,i) is a subcomplex of the aspherical G(s,i). By step 3 it is aspherical, so the loops are homotopic inside T_i.
7. **Removing overlaps** (in `main`). Give each 2-cell to the first class containing it and delete it from the others. Since the dimension is at most 2, the boundary of a 2-cell contains no 2-cells, so the smaller classes are still subcomplexes. By step 3 they are still aspherical.

## Why the hypothesis is needed

The hypothesis enters at two separate points.

- **Step 6:** the covers G(s,i) vary with s. A finite piece of T_i is only known to sit inside some aspherical G(s,i), and the homotopy killing a sphere there may use cells outside T_i. Without Whitehead's claim, nothing forces the sphere to die inside T_i.
- **Step 7:** deleting 2-cells from an aspherical 2-complex is exactly the operation whose effect on asphericity is unknown.

For k = 1 the statement is an ordinary compactness fact. For k ≥ 2 this argument depends on the wild claim. The result is also not a rephrasing of the hypothesis: it starts from a complex not assumed aspherical, and it asserts that some cover exists rather than that a given subcomplex is aspherical.

```lean
open Topology Topology.RelCWComplex

/-- The subcomplex `F` consists of finitely many cells. -/
def HasFinitelyManyCells {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (F : Subcomplex C) : Prop :=
  Set.Finite {p : (Σ n : ℕ, RelCWComplex.cell C n) | p.2 ∈ F.I p.1}

/-- The subcomplex `F` is a union of `k` aspherical subcomplexes (overlaps allowed). -/
def IsUnionOfAspherical {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (k : ℕ) (F : Subcomplex C) : Prop :=
  ∃ G : Fin k → Subcomplex C,
    (∀ i, IsAsphericalSpace (G i).carrier) ∧ (⋃ i, (G i).carrier) = F.carrier

/-- If every finite subcomplex of a CW complex `C` of dimension at most 2 is a union of `k`
aspherical subcomplexes, then `C` is a union of `k` aspherical subcomplexes,
no two of which share a 2-cell. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    ∀ k : ℕ,
      (∀ F : Subcomplex C, HasFinitelyManyCells F → IsUnionOfAspherical k F) →
      ∃ G : Fin k → Subcomplex C,
        (∀ i, IsAsphericalSpace (G i).carrier) ∧
        (⋃ i, (G i).carrier) = C ∧
        ∀ i j, i ≠ j → Disjoint ((G i).I 2) ((G j).I 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Bottom line:** FROM_WILD is NO because of a preprint posted yesterday, not because of a flaw in the argument. The hypothesis appears to be a theorem now, so Result would hold unconditionally. If you discount that preprint, I would answer YES.

**MATCH**
- The headline and the "Result" paragraph say what the Lean says:
  - C has dimension at most 2 and may be infinite, with no connectedness or asphericity assumed.
  - k is fixed, and the finite covers may overlap and vary with the finite piece.
  - The global cover has k aspherical members with pairwise disjoint sets of 2-cells.
- "Aspherical" correctly means π_n = 0 for n ≥ 2 at every basepoint, with no connectedness required.
- The edge cases are harmless. For k = 0, C is forced to be empty, and empty classes count as aspherical.
- Lean quantifies over `X : Type` (universe 0), which the English does not mention. This is cosmetic.
- The Ramsey remark is correct, but it is commentary and not part of Result.

**FROM_WILD**
- **Status of the hypothesis:** Bartholdi, Ionin, Kuzminskiy and Mikhailov, "On the Whitehead asphericity conjecture" (arXiv:2612.22493, submitted 14 Dec 2026), claim a full proof. Their Corollary C says every connected subcomplex of an aspherical 2-complex is aspherical, which is the Hypothesis.
- **Formal support:** They link a Lean 4 formalization using Mathlib CW structures. Its README describes it as complete, with an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`. It also says the group-theoretic input is proved in the case needed, not assumed.
- **Consequence:** If this stands, "Status: open" is out of date and Result follows from known mathematics. Your rule says NO in that case, and also NO if unsure.
- **What I did not check:** I did not build the repository or check the proof. I read the paper and README only through a page-summarising tool. The paper is one day old and unrefereed. Building the repository and checking its Corollary C against your `Hypothesis` would settle this.
- **Apart from the preprint, the use of the hypothesis is genuine:**
  - Steps 6 and 7 both need asphericity to pass to subcomplexes. I found no unconditional route for k ≥ 2.
  - The k = 1 case is unconditional, by compactness.
  - Result is not an evident restatement or special case of the hypothesis.
- **Hostile remark on depth:** Whitehead's claim is used only to make "aspherical" a hereditary property. The rest is the standard de Bruijn–Erdős/Rado compactness argument, which works for any hereditary property of finite character. The topological content beyond the hypothesis is thin.

**NOVELTY**
- I searched for:
  - unions, covers and partitions of 2-complexes into aspherical subcomplexes
  - compactness and de Bruijn–Erdős versions
  - arboricity and Ramsey analogues
  - known consequences of the Whitehead conjecture
- I found no statement of this result. Absence from a web search is weak evidence, and an expert would probably call it a routine corollary once heredity is known.
- Nearest items, none of which appears to state it (the first two checked by abstract only):
  - arXiv:2610.10074 covers finite chains of 2-complexes and acyclic covers.
  - arXiv:2612.00596 covers 3-manifold groups and Whitehead's question.
  - The de Bruijn–Erdős theorem is the combinatorial template.
- Two other claimed proofs of the conjecture exist, arXiv:2303.04368 (Kawauchi) and arXiv:2107.12293. I did not rely on either.

**Worth keeping?** Not as a consequence of an open conjecture, unless the new proof fails. It could be kept as a small, apparently unrecorded corollary of the new theorem.

Sources:
- [On the Whitehead asphericity conjecture, arXiv:2612.22493](https://arxiv.org/abs/2612.22493)
- [Lean formalization repository](https://github.com/madoka-wizard/whitehead-conjecture)
- [arXiv:2610.10074](https://arxiv.org/abs/2610.10074)
- [arXiv:2612.00596](https://arxiv.org/abs/2612.00596)
- [arXiv:2107.12293](https://arxiv.org/abs/2107.12293)
- [arXiv:2303.04368](https://arxiv.org/pdf/2303.04368)
- [Whitehead conjecture, Wikipedia](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [De Bruijn–Erdős theorem, Wikipedia](https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory))
