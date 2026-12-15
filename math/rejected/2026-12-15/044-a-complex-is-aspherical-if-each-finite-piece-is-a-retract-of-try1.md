# A complex is aspherical if each finite piece is a retract of a subcomplex of some aspherical 2-complex

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [044-a-complex-is-aspherical-if-each-finite-piece-is-a-retract-of-try1.lean](044-a-complex-is-aspherical-if-each-finite-piece-is-a-retract-of-try1.lean)

## Result

Let E be a subcomplex of a CW complex C in a Hausdorff space (for example E = C). No assumption is made on the dimension or connectedness of E.

Suppose that for every subcomplex F of E with finitely many cells there is some connected aspherical CW complex D of dimension at most 2 such that F is a retract of a subcomplex G of D. That is, there are continuous maps i : F → G and r : G → F with r ∘ i = id. Then E is aspherical.

The host D may live in a different space for each F. The hosts need not be compatible with one another, G need not be connected, and F is not assumed to be aspherical. So asphericity of an infinite complex can be certified by unrelated embeddings of its finite pieces into aspherical 2-complexes.

## How it follows from the hypothesis

1. **Homotopy criterion.** A space is aspherical exactly when, for n ≥ 2, any two maps of the n-cube that send the boundary to the same point are homotopic relative to the boundary. If two such maps into Y lift through a map r : Z → Y to based cube maps into an aspherical space Z, then they are homotopic in Y.
2. **Components are subcomplexes.** A connected component of a subcomplex G is closed. Open cells are connected, so the component is also a union of open cells.
3. **Use of the hypothesis.** Let G be any subcomplex of a host D. The image of a cube is connected, so it lies in one component K of G. The hypothesis says K is aspherical, so the required homotopy exists in K and hence in G. Thus G is aspherical even when it is disconnected.
4. **Retracts.** By step 1 applied to i and r, the finite piece F is aspherical.
5. **Finite closure of cells.** By strong induction on dimension, each cell lies in a finite set of cells whose union contains all the corresponding closed cells.
6. **Compactness.** A compact set K meets only finitely many open cells. To see this, choose one point of K in each open cell it meets. By step 5, every subset of the chosen points meets each closed cell in a finite set, so it is closed. A finite subcover argument then shows there are finitely many chosen points.
7. **Finite subcomplexes inside E.** By steps 5 and 6, every compact subset of E lies in a finite subcomplex F of C contained in E.
8. **Conclusion.** Two based cube maps into E have images in a common finite F. By step 4 they are homotopic in F, hence in E.

## Why the hypothesis is needed

The assumption on F only says that it sits, as a retract, inside a subcomplex of something aspherical. Passing from the aspherical host D to its subcomplex G is exactly where spherical classes could appear, and only Whitehead's claim excludes this. Compactness and retraction arguments give no control at that step.

The theorem `reverse` confirms this: the Result implies the full hypothesis. If C is a connected aspherical 2-complex and E is a subcomplex, then each finite F inside E is a retract of itself inside the host C, so the Result makes E aspherical. An unconditional proof of the Result would therefore settle Whitehead's conjecture.

```lean
open Topology Topology.RelCWComplex

/-- The subcomplex `F` consists of finitely many cells. -/
def HasFinitelyManyCells {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (F : Subcomplex C) : Prop :=
  Set.Finite {p : (Σ n : ℕ, RelCWComplex.cell C n) | p.2 ∈ F.I p.1}

/-- `Z` is a retract of some subcomplex of some connected aspherical CW complex
of dimension at most 2. -/
def IsRetractInAspherical (Z : Type) [TopologicalSpace Z] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (D : Set Y) (_ : CWComplex D),
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell D n)) ∧
    IsConnected D ∧
    IsAsphericalSpace D ∧
    ∃ (G : Subcomplex D) (i : C(Z, G.carrier)) (r : C(G.carrier, Z)), ∀ z : Z, r (i z) = z

/-- If every finite subcomplex contained in `E` is a retract of a subcomplex of some
connected aspherical 2-complex (depending on the finite piece), then `E` is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (E : Subcomplex C),
    (∀ F : Subcomplex C, HasFinitelyManyCells F → F.carrier ⊆ E.carrier →
      IsRetractInAspherical F.carrier) →
    IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English and the Lean agree on every point I checked:
- C and E are arbitrary, with no dimension or connectedness assumption.
- The condition covers every finite-cell subcomplex F of C with F ⊆ E.
- The host D may vary with F. It is connected, aspherical and of dimension at most 2.
- G may be disconnected, and i and r are continuous with r∘i = id.
- The conclusion is that π_n is trivial for all n ≥ 2 at every basepoint, so "aspherical" does not include connected. The English says connectedness is not assumed, but it should state this convention explicitly.
- The title is looser than the body: "complex" means a CW complex, and "piece" means a finite subcomplex.

**FROM_WILD.** The Result is not known unconditionally, and the hypothesis is not decorative. By the author's own `reverse` theorem, the Result implies the full conjecture, so it is open if the conjecture is. I answer NO because it is a restatement:
- **It is equivalent to the hypothesis.** Hypothesis ⇔ Result, and the reverse direction is immediate: take F as a retract of itself inside the host C.
- **The hypothesis is used once, as a black box.** It is applied to the components of G ⊆ D, which is exactly its own statement. Everything else is standard and holds without it:
  - A retract of an aspherical space is aspherical, because π_n(F) injects into π_n(G).
  - A compact set lies in a finite subcomplex, so π_n commutes with the directed union of finite subcomplexes.
  - Asphericity can be checked one component at a time.
- **The extra generality is only formal.** The Result says that the class "subcomplexes of aspherical 2-complexes", once assumed aspherical, stays aspherical under retracts and directed unions. The same holds for any class of aspherical complexes. No new consequence of Whitehead's claim appears, such as one about groups, cohomological dimension or Eilenberg–Ganea.
- The section "Why the hypothesis is needed" shows equivalence, which supports the restatement objection.

**NOVELTY.** I ran three web searches, covering equivalent formulations with finite subcomplexes and retracts, Howie's finite/infinite-chain reduction, and "subaspherical" complexes with retracts. I worked from search summaries and did not read the papers in full. None showed this exact retract-and-finite-piece statement. NOT FOUND therefore means only that the wording was not located, and the ingredients are textbook. Close relatives:
- **Howie (1983):** a counterexample can be taken to be either finite or the union of an infinite chain of finite non-aspherical subcomplexes. This is the established finite-piece analysis of the problem. [Cambridge](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95) is a related paper on the problem, and the reduction is discussed in [arXiv 1501.06875](https://arxiv.org/pdf/1501.06875) and [arXiv 1203.5348](https://arxiv.org/pdf/1203.5348).
- **Equivalent forms and analogues:** [arXiv 2105.00281](https://arxiv.org/pdf/2105.00281) covers rational and p-adic analogues. The search summary also reports an equivalent form about finite subcomplexes of contractible 2-complexes.
- **Finite chains of two-complexes:** [arXiv 2610.10074](https://arxiv.org/pdf/2610.10074).
- **Claimed proof:** Kawauchi, [arXiv 2303.04368](https://arxiv.org/pdf/2303.04368), claims the full conjecture by reducing to finite subcomplexes of locally finite contractible 2-complexes. I found no confirmation that it is accepted. If it is correct, the Result would hold unconditionally.
- **Background:** [Wikipedia](https://en.wikipedia.org/wiki/Whitehead_conjecture).

**Verdict:** not worth keeping as a consequence of the conjecture. It is at most a formalized equivalent form, with routine closure under retracts and directed unions.
