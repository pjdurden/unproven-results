# Iterated loop spaces of connected subcomplexes of aspherical 2-complexes are simply connected at the constant loop

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [044-iterated-loop-spaces-of-connected-subcomplexes-of-aspherical-try2.lean](044-iterated-loop-spaces-of-connected-subcomplexes-of-aspherical-try2.lean)

## Result
Let C be a connected aspherical CW complex with no cells above dimension 2, and let E be a connected subcomplex of C. Take any point e of E and any m ≥ 0. Let Ω^{m+1}(E, e) be the space of maps from the (m+1)-cube into E that send the boundary of the cube to e, with the compact-open topology. The fundamental group of this space, based at the constant map, is trivial.

For m = 0 this says the based loop space ΩE is simply connected at the constant loop. In general it says no iterated loop space of E has a non-contractible loop through its basepoint.

## How it follows from the hypothesis
1. Take C, E, e and m as above. The hypothesis says E is aspherical, so π_{m+2}(E, e) is a subsingleton, because m + 2 ≥ 2.
2. Mathlib's loop-space homeomorphism `loopHomeo` splits the (m+2)-cube into one distinguished coordinate and the other m+1 coordinates. This turns maps (I^{m+2}, ∂) → (E, e) into loops in Ω^{m+1}(E, e) based at the constant map, and it respects homotopy rel boundary. Mathlib packages this as `homotopyGroupEquivFundamentalGroup`, an equivalence π_{m+2}(E, e) ≃ π_1(Ω^{m+1}(E, e), const).
3. An equivalence pulls a subsingleton back to a subsingleton, so π_1(Ω^{m+1}(E, e), const) is trivial.
4. Reverse direction: if the Result holds, then for each n ≥ 2 write n = m + 2. The same equivalence, used forwards, makes π_n(E, e) a subsingleton. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
The Result is a statement about the topology of a mapping space, so the cell structure of E alone does not decide it. Without the hypothesis it fails as soon as E has a nontrivial second homotopy group. For example, if E were a 2-sphere, ΩS² would have π_1(ΩS²) ≅ π_2(S²) ≅ ℤ. The only reason E cannot contain such a spherical class is that E sits inside an aspherical 2-complex, and that is exactly what Whitehead's conjecture claims. Step 4 shows the Result carries the full strength of the conjecture, so it cannot be proved without it.

```lean
open Topology Topology.RelCWComplex

/-- For a connected subcomplex `E` of a connected aspherical CW complex of dimension at most 2,
every iterated loop space `Ω^{m+1}(E, e)` (maps from the `(m+1)`-cube, indexed by the nonzero
coordinates of `Fin (m+2)`, sending the boundary to `e`) has trivial fundamental group at the
constant loop. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    IsConnected C →
    IsAsphericalSpace C →
    ∀ E : Subcomplex C, IsConnected E.carrier →
    ∀ (m : ℕ) (e : E.carrier),
      Subsingleton
        (FundamentalGroup (GenLoop {j : Fin (m + 2) // j ≠ 0} E.carrier e) GenLoop.const)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean statement. The Lean takes a CW complex C with no cells above dimension 2, assumes C is connected and aspherical (π_n trivial for all n ≥ 2 at every basepoint), and takes a connected subcomplex E. It concludes that for every m and every e in E, π_1 of `GenLoop {j : Fin (m+2) // j ≠ 0} E e` at `GenLoop.const` is a subsingleton. In English that is π_1(Ω^{m+1}(E, e), const) = 1, which is what the summary says. It claims nothing extra.
- **FROM_WILD:** The Result is the Hypothesis rewritten through a standard identity. For any space, π_{m+2}(E, e) ≅ π_1(Ω^{m+1}(E, e), const) (Mathlib's `homotopyGroupEquivFundamentalGroup`). The writeup's own step 4 proves the Result implies the Hypothesis, so the two are equivalent. The Hypothesis is used, but only by rewriting its conclusion with the textbook fact π_n(X) ≅ π_1(Ω^{n-1}X). That is a restatement, not a consequence, so by the stated rule this is NO. The Result adds nothing beyond Whitehead's conjecture.
- **NOVELTY:** The identity behind it is standard textbook homotopy theory. I searched for "Whitehead asphericity conjecture loop space subcomplex π_n ≅ π_1 Ω^{n-1}" and found no paper treating this restatement as a result. That is expected, since it is just the conjecture in loop-space form. It is marked KNOWN because the content is the conjecture plus a standard fact.
- **Side note:** The search turned up a claimed proof of the conjecture: Bartholdi et al., arXiv 2612.22493, Dec 2026, cited by MathWorld and Wikipedia. I did not verify it. If it holds, the Result becomes a theorem, but still a trivial corollary. Earlier claimed proofs (Kawauchi, Pasku) are also unverified.
- **Verdict:** Not worth keeping. It is a renamed copy of the hypothesis.

Sources:
- [Whitehead conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [MathWorld: Whitehead Asphericity Conjecture](https://mathworld.wolfram.com/WhiteheadAsphericityConjecture.html)
- [Kawauchi, arXiv 2303.04368](https://arxiv.org/pdf/2303.04368v1)
- [Pasku, arXiv 1407.6283](https://arxiv.org/abs/1407.6283v3)
- [A new approach to Whitehead's asphericity question, arXiv 1203.5348](https://arxiv.org/pdf/1203.5348)
