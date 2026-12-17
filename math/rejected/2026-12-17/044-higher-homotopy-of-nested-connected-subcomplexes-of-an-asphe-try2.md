# Higher homotopy of nested connected subcomplexes of an aspherical 2-complex injects

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [044-higher-homotopy-of-nested-connected-subcomplexes-of-an-asphe-try2.lean](044-higher-homotopy-of-nested-connected-subcomplexes-of-an-asphe-try2.lean)

## Result
Let C be a connected, aspherical CW complex with no cells above dimension 2. Let E ⊆ F be subcomplexes of C, with E connected. Fix n ≥ 2 and a basepoint y in E. Suppose two based n-spheres p and q in E become homotopic rel boundary once they are pushed into F. Then they were already homotopic rel boundary inside E.

So for every n ≥ 2, the inclusion E → F is injective on π_n. Enlarging a connected subcomplex never makes two different higher-dimensional spheres homotopic. Any homotopy found in the larger complex can be replaced by one inside the smaller complex. This holds even when F is not known to be aspherical.

## How it follows from the hypothesis
1. `pushLoop` composes a based n-loop in a subset A with the inclusion into a larger subset B, giving a based n-loop in B. The boundary condition still holds because the inclusion fixes the basepoint. This is checked one coordinate at a time.
2. Lemma `homotopic_of_subsingleton`: suppose π_n(Y, y) is a subsingleton. Then any two based n-loops in Y have equal classes in the quotient that defines `HomotopyGroup`. `Quotient.exact` turns that equality back into the homotopy relation, so the two loops are homotopic rel boundary.
3. Apply the Hypothesis to C and the connected subcomplex E. This shows that E is aspherical, so π_n(E, y) is a subsingleton for every n ≥ 2.
4. Step 2 then gives a homotopy between p and q inside E, whatever happens in F.

## Why the hypothesis is needed
Take F to be C itself. Since C is aspherical, any two n-loops are homotopic in C, so the premise always holds. The conclusion then says that π_n(E) is trivial for every connected subcomplex E, which is exactly Whitehead's conjecture. So for general nested pairs, injectivity of π_n(E) → π_n(F) is at least as strong as the open conjecture. Knowing that C is aspherical says nothing directly about the spheres in a subcomplex. The result holds only because of the claim that deleting cells cannot create spherical holes.

```lean
open Topology Topology.RelCWComplex

/-- Push a based `n`-loop in a subset `A` forward along the inclusion into a larger subset `B`. -/
def pushLoop {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) {n : ℕ} {y : A}
    (p : GenLoop (Fin n) A y) : GenLoop (Fin n) B (⟨y.1, h y.2⟩ : B) :=
  ⟨⟨fun z => ⟨(p.1 z).1, h (p.1 z).2⟩,
      (continuous_subtype_val.comp p.1.continuous).subtype_mk (fun z => h (p.1 z).2)⟩,
    fun t ht => Subtype.ext (by
      show ((p.1 t : A) : X) = (y : X)
      first
        | exact congrArg Subtype.val (p.2 t ht)
        | simpa using congrArg Subtype.val (p.2 t ht))⟩

/-- In a connected aspherical CW complex of dimension at most 2, for nested subcomplexes
`E ⊆ F` with `E` connected, two based `n`-spheres (`n ≥ 2`) in `E` that become homotopic
in `F` were already homotopic in `E`: the inclusion is injective on `π_n`. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ (E F : Subcomplex C) (hEF : E.carrier ⊆ F.carrier), IsConnected E.carrier →
      ∀ (n : ℕ), 2 ≤ n → ∀ (y : E.carrier) (p q : GenLoop (Fin n) E.carrier y),
        GenLoop.Homotopic (pushLoop hEF p) (pushLoop hEF q) → GenLoop.Homotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what the Lean `Result` says. The setting is a connected, aspherical CW complex C of dimension at most 2, with subcomplexes E ⊆ F, E connected, n ≥ 2 and a basepoint in E. If p and q become homotopic rel boundary after pushing into F, they were already homotopic in E. Neither version asks for F to be connected or aspherical, and the English says so. The English also calls this "injective on π_n", which is correct: rel-boundary homotopy of generalized loops is what defines the classes in π_n. Nothing extra is claimed.
- **FROM_WILD: NO. The result is the hypothesis in another form.** The submission's own "Why the hypothesis is needed" section shows this. Set F = C. Since C is aspherical, the premise always holds, so the Result gives π_n(E) = 0 for every connected subcomplex E. That is exactly the Hypothesis. The other direction is the Lean proof itself: apply the Hypothesis to E, and then p ~ q holds for trivial reasons and F plays no part. So Result ⇔ Hypothesis, and the step that does the work just instantiates the hypothesis at E. The "injectivity" framing adds nothing: in the proof the target F is never used. This is a decorative restatement, not a consequence.
- **NOVELTY: KNOWN.** Saying that subcomplexes of an aspherical 2-complex have trivial π_n (n ≥ 2), or that inclusions behave well on π₂, is standard. It is Whitehead's question itself, which the literature also states in terms of sub-presentations of aspherical presentations and inclusion-induced maps on π₂. Search: "Whitehead asphericity conjecture equivalent formulation subcomplex inclusion injective π_2". It found these formulations, but not this exact "injective on π_n for nested E ⊆ F" wording. Since the wording is trivially equivalent to the conjecture, that does not make it novel.
  - https://en.wikipedia.org/wiki/Whitehead_conjecture
  - https://arxiv.org/pdf/1407.6283
  - https://arxiv.org/pdf/2610.10074
  - https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/an-embedding-for-2-of-a-subcomplex-of-a-finite-contractible-twocomplex/10882E5C00C7FD1EBA33772C2C6637D3
- **Verdict: not worth keeping.** The result is equivalent to the hypothesis, and the proof is "apply the hypothesis, then quotient exactness".
