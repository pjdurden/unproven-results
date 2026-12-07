# Retracts of subcomplexes of 2-complexes that are retracts of aspherical spaces are aspherical

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [044-retracts-of-subcomplexes-of-2-complexes-that-are-retracts-of-try2.lean](044-retracts-of-subcomplexes-of-2-complexes-that-are-retracts-of-try2.lean)

## Result
Let Y be a connected aspherical space. Y can be any topological space, for example an aspherical manifold or any K(G,1). Let C be a CW complex of dimension at most 2 that is a retract of Y. This means there are continuous maps i : C → Y and r : Y → C with r ∘ i = id. Let E be a connected subcomplex of C, and let Z be any space that is a retract of E. Then Z is aspherical: π_n(Z, z) is trivial for every n ≥ 2 and every basepoint z.

C is not assumed to be connected or aspherical. Both facts come from Y. Z does not need to be a CW complex or to sit inside C.

## How it follows from the hypothesis
1. **Pushing loops forward.** A continuous map i : A → Y carries a generalized n-loop γ in A (a cube map sending the boundary to a) to the n-loop i ∘ γ in Y at i(a). This is `pushLoop`.
2. **A retract of an aspherical space is aspherical.** This is `aspherical_of_retract`. Take two classes in π_n(A, a) with representatives γ and δ.
   - π_n(Y, i(a)) is a subsingleton, so [i ∘ γ] = [i ∘ δ].
   - Quotient exactness then gives a homotopy H from i ∘ γ to i ∘ δ relative to the cube boundary.
   - Composing H with r gives a homotopy rel boundary from r ∘ i ∘ γ to r ∘ i ∘ δ.
   - Since r ∘ i = id, both ends are equal to γ and δ (by `ContinuousMap.ext`), so [γ] = [δ].
3. **C is connected.** r is surjective because r(i(c)) = c. So C is the continuous image of the connected space Y, and it is connected as a subset of X.
4. **C is aspherical.** Apply step 2 to the pair (i, r).
5. **Apply the hypothesis.** C now has dimension at most 2, is connected and is aspherical. Whitehead's hypothesis therefore makes the connected subcomplex E aspherical.
6. **Pass to Z.** Apply step 2 again to the retraction of E onto Z.

The `reverse` theorem proves the converse: take Y = C, Z = E, and identity maps. So the Result is equivalent to the hypothesis while asking strictly less of C.

## Why the hypothesis is needed
Take Y = C and Z = E with identity maps. Then the Result says exactly that every connected subcomplex of a connected aspherical complex of dimension at most 2 is aspherical. This is Whitehead's 1941 question, which is still open, and `reverse` proves this implication in Lean.

So an unconditional proof of the Result would settle the conjecture. The only part of the asphericity conclusion that comes from outside the hypothesis is the retraction bookkeeping in steps 1, 2 and 6, which on its own cannot make a subcomplex aspherical.

```lean
open Topology Topology.RelCWComplex

/-- If a 2-dimensional CW complex `C` is a retract of a connected aspherical space `Y`,
then every space `Z` that is a retract of a connected subcomplex `E` of `C` is aspherical. -/
def Result : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], ConnectedSpace Y → IsAsphericalSpace Y →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    ∀ (i : C(C, Y)) (r : C(Y, C)), (∀ c, r (i c) = c) →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (Z : Type) [TopologicalSpace Z] (j : C(Z, E.carrier)) (s : C(E.carrier, Z)),
      (∀ z, s (j z) = z) → IsAsphericalSpace Z
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement lines up with the Lean `Result` clause by clause. Y is connected and aspherical. C has no cells above dimension 2. The maps i and r satisfy r ∘ i = id. E is a connected subcomplex, and Z is a retract of E. The conclusion is that Z is aspherical. The English does not claim more than the Lean says.
- **From wild: no.** The Result is the hypothesis with retraction bookkeeping added. It is not something new that follows from it.
  - "A retract of an aspherical space is aspherical" is a standard textbook fact: π_n of a retract is a direct summand. All the hypothesis-independent content of the Result is this fact.
  - Allowing C to be a retract of an aspherical Y adds nothing. It is the same as saying C is connected and aspherical, which is the hypothesis's own premise.
  - Allowing Z to be a retract of E only applies the same fact once more after the conclusion.
  - The writeup admits this. Its `reverse` theorem (take Y = C, Z = E, identity maps) shows the Result is equivalent to the hypothesis. So it is a restatement with trivial padding, and the hypothesis is just instantiated.
  - The claim that it "asks strictly less of C" is cosmetic, because the extra assumption on C has to be removed by the retraction lemma before the hypothesis can be applied.
- **Novelty.** The retraction lemma is classical. The literature already has many equivalent forms of Whitehead's conjecture: subpresentations of aspherical presentations (Ivanov), the almost-aspherical generalization, and the equivalence in Berrick–Hillman Cor. 4.8 cited by Mikhovich. This retract-padded version adds nothing of research value. My search did not find this exact retract wording written out, but it is an immediate corollary of what is known.
- Search: "Whitehead asphericity conjecture retract of aspherical space is aspherical equivalent formulations."
- Sources: [Wikipedia – Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture), [Mikhovich, arXiv 2105.00281](https://arxiv.org/pdf/2105.00281), [AMS ERA 1998 (Ivanov)](https://www.ams.org/journals/era/1998-04-15/S1079-6762-98-00052-3), [arXiv 1407.6283](https://arxiv.org/pdf/1407.6283).
- **Verdict:** don't keep it. It is a tautological repackaging of the conjecture.
