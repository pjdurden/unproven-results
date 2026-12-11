# Every connected subcomplex of a 2-complex that is a retract of a real normed space is aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [044-every-connected-subcomplex-of-a-2-complex-that-is-a-retract-try2.lean](044-every-connected-subcomplex-of-a-2-complex-that-is-a-retract-try2.lean)

## Result

Let `X` be a real normed space and let `C ⊆ X` be a CW complex with no cells above dimension 2. Suppose `C` is a retract of `X`, meaning there is a continuous map `r : X → X` with image inside `C` that fixes every point of `C`. Then every connected subcomplex `E` of `C` is aspherical: `π_n(E, e)` is trivial for every `n ≥ 2` and every basepoint `e`.

Classically, the 2-complexes that are retracts of a normed space include every finite contractible 2-complex. Such a complex embeds as a closed absolute retract in some `ℝ^N`, so the dunce hat and Bing's house both qualify. The Result therefore says that every connected subcomplex of any of these spaces is aspherical. Neither the Result nor `C` assumes anything about the homotopy groups of `C`. The proof derives the asphericity of `C` from the retraction and then gets the asphericity of `E` from the conjecture.

## How it follows from the hypothesis

1. **`C` is connected.** `C` equals the range of `r`: each point of `C` is fixed by `r`, and `r` maps into `C`. The whole space `X` is convex and nonempty, so it is path-connected. The continuous image `r(X) = C` is therefore connected. (`hrange`, `hconn`)
2. **`C` is aspherical at every basepoint** (lemma `retract_aspherical`). Fix `n ≥ 2` and a basepoint `y ∈ C`. Take two generalized loops `p, q : Iⁿ → C` that both send `∂Iⁿ` to `y`. Define the homotopy `H(t, s) = r((1 - t)·p(s) + t·q(s))`.
   - It lands in `C` because `r` maps into `C`.
   - It is continuous because the vector operations and `r` are continuous.
   - At `t = 0` it equals `r(p(s)) = p(s)`, and at `t = 1` it equals `q(s)`, because `r` fixes `C`.
   - On the boundary it equals `r((1 - t)y + t y) = r(y) = y`.
   
   So `p` and `q` are homotopic relative to `∂Iⁿ`, which means the homotopy group `HomotopyGroup (Fin n) C y` has at most one element.
3. **The conjecture applies.** `C` has dimension at most 2 (assumed), is connected (step 1) and is aspherical (step 2). The Hypothesis then says every connected subcomplex `E` is aspherical. (`main`)

## Why the hypothesis is needed

The retraction only gives information about `C`. A subcomplex `E` is generally not a retract of `X`, nor of `C`, and nothing about `r` carries over to the homotopy groups of `E`. Deleting cells from a contractible 2-complex can produce a complex whose second homotopy group is not obviously zero. Showing that it is zero is exactly Whitehead's question restricted to contractible complexes, and that case is not known in general. Once the retraction has done its job in step 2, the conjecture is the only thing that moves asphericity from `C` down to `E`.

```lean
open Topology Topology.RelCWComplex

/-- Every connected subcomplex of a CW complex of dimension at most 2 that is a retract
of a real normed space is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    (∃ r : C(X, X), (∀ x, r x ∈ C) ∧ ∀ x ∈ C, r x = x) →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as the Lean statement. In both, C is a CW subset of a real normed space, has no cells above dimension 2, is a retract of the space, and every connected subcomplex of it is aspherical. The note about "finite contractible 2-complexes, e.g. the dunce hat and Bing's house" is extra commentary, not part of the claim.
- **Not from the wild part.** A retract of a normed space is contractible. So the Result is just the Hypothesis restricted to contractible 2-complexes. It is a special case, not a consequence that needs the wild part. Step 2 of the proof is the standard fact that a retract of a contractible space is contractible. That step only checks that the conjecture's assumptions hold. The conjecture itself is used once and directly, to pass from C to E.
- **The special case adds nothing.** It is well known that the contractible case is equivalent to the full conjecture. An aspherical 2-complex has a contractible 2-dimensional universal cover, and subcomplexes lift to it. Howie's reduction also shows that any counterexample would involve a contractible complex. The Result is therefore the core form of the conjecture, restricted only by the condition that it embeds as a retract of a normed space. Nothing new is derived.
- **Novelty: known.** The reduction to contractible 2-complexes is standard (Gersten, Howie, Kawauchi).
  - Kawauchi, Whitehead aspherical conjecture via ribbon sphere-link: https://arxiv.org/pdf/2303.04368
  - Howie, On 2-dimensional aspherical complexes and a problem of J.H.C. Whitehead (Cambridge abstract): https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-2dimensional-aspherical-complexes-and-a-problem-of-j-h-c-whitehead/C0DCBDF7B3FCFDEE64FF59F981DB1B95
  - Related work: https://arxiv.org/pdf/2210.02304 and https://arxiv.org/pdf/1203.5348
- **Verdict:** not worth keeping. It restates the conjecture in its standard contractible form.
