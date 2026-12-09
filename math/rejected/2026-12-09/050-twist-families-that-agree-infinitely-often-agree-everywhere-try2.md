# Twist families that agree infinitely often agree everywhere

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [050-twist-families-that-agree-infinitely-often-agree-everywhere-try2.lean](050-twist-families-that-agree-infinitely-often-agree-everywhere-try2.lean)

## Result
Take a braid word `r` on `n` strands and a braid word `r'` on `n'` strands, each closing to a knot. Fix twist positions `i` and `j` with `i+1<n` and `j+1<n'`. For each `k`, form two knots: one by putting `k` full twists `σ_i^2` in front of `r`, the other by putting `k` full twists `σ_j^2` in front of `r'`. Suppose these two knots are isotopic for infinitely many `k`. Then they are isotopic for every `k`. In particular, taking `k = 0`, the closures of `r` and `r'` are already isotopic.

## How it follows from the hypothesis
1. Twisting preserves knots. Two equal letters cancel in the strand permutation, so every `σ_i^{2k} r` is again a knot word. Flipping crossings does not change the strand indices, so every flipped word is also a knot word.
2. Fix a knot invariant `v` of finite type of order `m`. Let `Sset N = {0,2,...,2N-2}`. Define `G N k` as the alternating sum of `v` over all flips of `twistWord i (k+N) r` at subsets of `Sset N`.
3. Flipping position `2N` turns that full twist into `σ_i⁻¹σ_i`. One free cancellation removes it. Since `v` is an invariant, this gives `G (N+1) k = G N (k+1) - G N k`. So `G N` is the `N`-th forward difference of `k ↦ v(σ_i^{2k} r)`.
4. The finite type condition applied to `Sset (m+1)` gives `G (m+1) ≡ 0`. The recursion then gives `G N ≡ 0` for every `N ≥ m+1`.
5. Newton's forward difference formula (`shift_eq_sum_fwdDiff_iter`), cut off using step 4, gives `v(σ_i^{2k} r) = Σ_{j≤m} C(k,j) G j 0`. Writing `C(k,j)` through `descPochhammer` gives a polynomial `P ∈ ℚ[X]` with `P(k) = v(σ_i^{2k} r)` for all `k`. The same argument gives a polynomial `Q` for the family of `r'`.
6. On the infinite set of `k` where the two knots are isotopic, `v` takes the same value on both. So `P - Q` has infinitely many roots, which forces `P = Q`. Hence `v` agrees on the two knots for every `k`.
7. This holds for every finite type invariant of every order, so the hypothesis makes the two knots isotopic for every `k`.

## Why the hypothesis is needed
Steps 1 to 6 hold without any assumption. They show only that no finite type invariant can tell the two `k`-th knots apart, for any `k`; in particular, none can tell `r` from `r'`. The step from "same finite type invariants" to "isotopic" is exactly what the hypothesis supplies, and no other step in the argument does it. Known topology does not give the conclusion either. There is no known theorem saying that two different twist families which agree infinitely often must also agree at `k = 0`.

```lean
/-- Add `k` full twists `σ_i^2` on strands `i, i+1` in front of the braid word `r`. -/
def twistWord (i k : ℕ) (r : BWord) : BWord := List.replicate (2 * k) (i, true) ++ r

/-- If two full-twist families of knots are isotopic for infinitely many twist numbers,
they are isotopic for every twist number (in particular the untwisted knots agree). -/
def Result : Prop :=
  ∀ (n i n' j : ℕ) (r r' : BWord), i + 1 < n → j + 1 < n' →
    IsKnotWord (n, r) → IsKnotWord (n', r') →
    Set.Infinite {k : ℕ | Isotopic (n, twistWord i k r) (n', twistWord j k r')} →
    ∀ k : ℕ, Isotopic (n, twistWord i k r) (n', twistWord j k r')
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English text says what `Result` says. It covers two braid knots `r` on `n` strands and `r'` on `n'` strands, with positions `i+1<n` and `j+1<n'`. If the closures of `σ_i^{2k} r` and `σ_j^{2k} r'` are Markov-equivalent for infinitely many `k`, they are Markov-equivalent for every `k`. The "in particular `k=0`" remark is correct, since `twistWord i 0 r = r`. The English adds nothing that the Lean statement lacks.

**From_wild: NO, for three reasons.**

1. **The work outside the hypothesis is a known theorem.** Steps 1–6 are the Dean–Trapp theorem (Trapp, "Twist sequences and Vassiliev invariants," JKTR 3(3) 1994, pp. 391–405; also J. Dean): a Vassiliev invariant of degree at most m is a polynomial of degree at most m on any twist sequence. Two polynomials that agree at infinitely many points are equal. After that, the hypothesis is used in a single step, applied to one particular pair of knots that no finite type invariant can tell apart. So `Result` is a special case of the hypothesis, reached through a known lemma. The proof contains no new idea beyond "hypothesis plus Dean–Trapp."

2. **The conclusion probably follows from known 3-manifold topology without the hypothesis.** Twisting `k` times along the circle `c` around strands `i, i+1` is the same as doing 1/k Dehn filling on `c` in the complement of the link `K ∪ c`. In the hyperbolic case the argument would go like this:
   - Thurston's hyperbolic Dehn surgery theorem: for large `k` the core of the filling is the unique shortest geodesic.
   - Mostow rigidity then lets the isometries between `K_{A,k}` and `K_{B,k}` restrict to homeomorphisms between the two link complements. There are only finitely many such homeomorphisms.
   - By pigeonhole, one of them works for infinitely many `k`. It then fixes infinitely many slopes on the `c` torus, so it acts as ±id there. Gordon–Luecke makes it preserve the meridian of `K`.
   - That one homeomorphism then extends to an isotopy for every `k`, including the orientation data.

   The non-hyperbolic cases (satellite, torus, or the trivial-twist case where the family is constant) need JSJ / Kouno–Motegi–Shibuya-type arguments. Baker–Motegi record that a knot type appears only finitely often in a nontrivial twist family. I haven't written out a full proof and I don't know of a published theorem stating this. But the claim in "Why the hypothesis is needed", that known topology does not give the conclusion, has not been shown. The result looks true unconditionally by standard (though non-trivial) geometric methods. So its truth does not rest on the open, wild part of the hypothesis.

3. **The rule for doubtful cases applies.** Since I'm unsure, the instructions say to answer NO.

**Novelty.** I found no source that states this "two twist families agreeing infinitely often agree everywhere" result. Its main ingredient, Vassiliev invariants being polynomial on twist sequences, is well known (Dean–Trapp). Eisermann's papers discuss it, and Chrisman extends it to virtual knots.

Searches: "twist sequences Vassiliev invariants polynomial in number of twists Trapp" and "twist families of knots K_n isotopic infinitely many n twisting circle Kouno Motegi Shibuya".

Sources:
- [Trapp, Twist sequences and Vassiliev invariants (JKTR)](https://worldscientific.com/doi/10.1142/S0218216594000289)
- [Eisermann, geometric characterization of Vassiliev invariants](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/geomchar.pdf)
- [Chrisman, Twist lattices (arXiv:0908.1538)](https://arxiv.org/pdf/0908.1538.pdf)
- [Baker–Motegi, stable crossing number of twist families (arXiv:2404.05308)](https://arxiv.org/html/2404.05308v1)
- [Motegi, Primeness of twisted knots (PAMS 1993)](https://www.ams.org/proc/1993-119-03/S0002-9939-1993-1181171-5/)
- [Wikipedia: Finite type invariant](https://en.wikipedia.org/wiki/Finite_type_invariant)
