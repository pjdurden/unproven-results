# Knots that are n-equivalent for every n through crossing-change cubes are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [050-knots-that-are-n-equivalent-for-every-n-through-crossing-cha-try1.lean](050-knots-that-are-n-equivalent-for-every-n-through-crossing-cha-try1.lean)

## Result
Fix two knots K and K', each given as a closed braid. Call K **n-equivalent to K'** if some braid diagram of K contains n+1 pairwise disjoint, nonempty sets of crossings C_0, ..., C_n with this property: changing all crossings in the union of any nonempty subfamily of the C_i gives a knot isotopic to K'. This is Ohyama's notion of n-triviality when K' is the unknot.

**Result:** if K is n-equivalent to K' for every n, then K and K' are isotopic. In particular, a knot that is n-trivial for every n is the unknot.

## How it follows from the hypothesis
1. Crossing changes keep the closure a knot. Flipping crossings changes neither the word length nor the generator indices, so validity and the strand permutation are unchanged (`strandPerm_flipAt`, `knot_flipAt`). Two flips compose to one flip along the symmetric difference of the two sets (`flipAt_flipAt`).
2. Fix a knot word p and an invariant v. Put F(Z) = v(flip_Z p) and define the difference operator D_A F(Y) = F(Y) - F(A Δ Y). Iterated differences Ds commute with one another (`D_comm`, `Ds_comm`). For distinct singletons, the iterated difference equals the alternating cube sum (`Ds_single`). So if v has order ≤ m, every iterated difference along m+1 distinct crossings vanishes at every base point, because the finite type condition applies to each flipped knot word (`single_vanish`).
3. Block lemma (`vanish`): this vanishing extends from m+1 distinct single crossings to m+1 pairwise disjoint *sets* of crossings. The proof is by induction on the number of blocks. If a function is killed by D_{c} for every c in A, then it is killed by D_A (`inv_of_single`). Commutation then moves the first block outside the induction, and the induction continues on the positions outside that block.
4. Cube evaluation (`cube`): suppose every nonempty union of the blocks gives the value c. Then the iterated block difference at the base point equals F(∅) - c. This uses induction on the list of blocks, and disjointness makes A ∪ U equal to A Δ U.
5. Fix a finite type invariant v of order m. Take the diagram p' of K from m-equivalence. Then 0 = Ds F(∅) = v(p') - v(K'). Also v(K) = v(p'), because p' is isotopic to K. So every finite type invariant takes the same value on K and K'. The hypothesis then makes K and K' isotopic.

## Why the hypothesis is needed
Steps 1 to 5 show that n-equivalence for all n forces every finite type invariant to agree on K and K'. That is the easy direction. Getting from agreement of all finite type invariants to isotopy is exactly the open part. Already for K' the unknot, the Result answers Ohyama's question of whether a knot that is n-trivial for all n must be trivial. That question is open, and by the Goussarov-Habiro theory it is tied to whether Vassiliev invariants detect the unknot. Allowing the diagram to change with n (through an isotopic p') keeps the condition from being vacuous.

```lean
/-- Union of a list of crossing sets. -/
def unionOf (L : List (Finset ℕ)) : Finset ℕ := L.foldr (· ∪ ·) ∅

/-- `p` is `m`-equivalent to `q` (Ohyama): some diagram `p'` of `p` has `m+1` pairwise
disjoint nonempty sets of crossings such that changing the crossings in any nonempty
union of them yields a knot isotopic to `q`. -/
def NEquivalent (m : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
    ∃ L : List (Finset ℕ), L.length = m + 1 ∧ L.Pairwise Disjoint ∧
      (∀ A ∈ L, A.Nonempty ∧ ∀ j ∈ A, j < p'.2.length) ∧
      ∀ L' : List (Finset ℕ), L'.Sublist L → L' ≠ [] →
        Isotopic (p'.1, flipAt (unionOf L') p'.2) q

/-- A knot that is `m`-equivalent to `q` for every `m` is isotopic to `q`. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q → (∀ m, NEquivalent m p q) → Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says and no more. The English "n+1 disjoint nonempty sets, every nonempty subfamily flipped gives K′" corresponds to `L.length = m+1`, `Pairwise Disjoint`, and nonempty sublists `L'` with the flipped word isotopic to `q`. Letting the diagram vary through an isotopic `p'` is stated in both versions.
- **Why FROM_WILD is NO.** The condition defined here is Goussarov's n-equivalence: n+1 disjoint sets of crossings where every nonempty sub-union of changes gives K′. The Goussarov–Habiro theorem says K and K′ are n-equivalent (Habiro's C_{n+1}-equivalent) exactly when all Vassiliev invariants of order ≤ n agree on them. That theorem covers both directions. So "n-equivalent for all n" means the same thing as "all finite type invariants agree", and Result is equivalent to the Hypothesis, not just implied by it.
  - The proof only formalizes the easy direction: n-equivalence forces the invariants to agree. Then it applies the Hypothesis.
  - Result is the Hypothesis seen through a known theorem. It is open exactly because the Hypothesis is open, and it adds no new consequence of the wild claim. The write-up's phrase "tied to … by Goussarov–Habiro" understates this: the two statements are equivalent.
  - The special case K′ = unknot (Ohyama's question about knots that are n-trivial for all n) is known to be the same as asking whether Vassiliev invariants detect the unknot.
- **What the formalization does add.** Lean checks the easy direction, the cube and difference-operator argument, for braid-word diagrams. That is a known fact, so I don't count it as novelty.
- **Indexing caveat.** Papers number this differently (C_n versus n-equivalence versus Ohyama n-trivial, shifted by one). Since Result quantifies over every n, the shift doesn't matter.
- **Searches.** One query: "Goussarov n-equivalence crossing changes disjoint sets Habiro theorem Vassiliev invariants". It found secondary sources for the equivalence theorem and the indexing conventions (below). It did not find the exact disjoint-crossing-change definition. That comes from Goussarov's paper "Interdependent Modifications of Links and Invariants of Finite Degree", which I did not retrieve.

Sources:
- [Habiro, arXiv math/0510460 (Thm 1: C_n-equivalence ⇔ invariants of degree < n agree, citing Goussarov and Habiro)](https://arxiv.org/pdf/math/0510460)
- [arXiv math/0110057 (Goussarov filtrations by disjoint variations; crossing changes)](https://arxiv.org/pdf/math/0110057)
- [Chmutov–Duzhin–Mostovoy survey, arXiv 1103.5628](https://arxiv.org/pdf/1103.5628)
- [Yasuhara, arXiv math/0412489](https://arxiv.org/pdf/math/0412489)
- [arXiv math/0111267 (index conventions)](https://arxiv.org/pdf/math/0111267v1)
- [Finite type invariant – Wikipedia](https://en.wikipedia.org/wiki/Finite_type_invariant)
