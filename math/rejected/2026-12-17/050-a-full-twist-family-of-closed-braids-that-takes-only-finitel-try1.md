# A full-twist family of closed braids that takes only finitely many knot types takes only one

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [050-a-full-twist-family-of-closed-braids-that-takes-only-finitel-try1.lean](050-a-full-twist-family-of-closed-braids-that-takes-only-finitel-try1.lean)

## Result
Take a braid word c on n strands whose closure is a knot, and a generator index i with i+1 < n. For each k, let K_k be the closure of the braid σ_i^{2k}·c. This is c with k full twists added between strands i and i+1. Every K_k is a knot. **Result:** if the family K_0, K_1, K_2, … contains only finitely many knot types up to isotopy, then every K_k is isotopic to K_0. Put another way, such a twist family has either exactly one knot type or infinitely many.

## How it follows from the hypothesis
1. Inserting σ_i^{2k} does not change the strand permutation, because a swap squared is the identity. It also keeps the word valid. So every K_k is a knot word. Flipping crossings leaves the first coordinate of each letter unchanged, so a flipped knot word is still a knot word (`knot_rep`, `knot_flip`).
2. Two facts about words. Flipping a set T of positions that all come before some point leaves the rest of the word unchanged (`flipAt_append`). Flipping one more position, at the second letter of a pair σ_iσ_i, turns that pair into σ_iσ_i⁻¹ (`flipAt_insert`, `flip_pair`).
3. Let S_r = {1, 3, …, 2r−1}, the positions of the second letters of the first r pairs in the twist block. Flipping the extra position 2r+1 lets one `cancel` move remove pair r. So for any knot invariant v, v(flip(T ∪ {2r+1}) of σ^{2(M+1)}c) = v(flip T of σ^{2M}c) (`step_eq`).
4. Define g(K) = v(K_K) and let Δ be the forward difference. Expanding a sum over the powerset of a set with one element added, and applying step 3, shows that the Vassiliev alternating sum over S_r at the word σ^{2(j+r)}c equals (Δ^r g)(j) (`vsum_succ`, `vsum_eq_iter`).
5. Suppose v is a knot invariant of finite type m. The set S_{m+1} has m+1 elements, so the alternating sum over it is zero. Therefore Δ^{m+1} g = 0.
6. Suppose there are only finitely many types. Then g takes only the values g(0), …, g(N−1), so g is bounded. By induction on m, a bounded sequence with Δ^{m+1} g = 0 has Δg = 0. The key case: if Δ²g = 0 then g is linear, g(k) = g(0) + k·Δg(0), and since g is bounded the Archimedean property forces Δg(0) = 0. So g is constant, which means v(K_k) = v(K_0) for every finite type invariant v.
7. The hypothesis then gives that K_k is isotopic to K_0.

## Why the hypothesis is needed
Steps 1 to 6 only show that every finite type invariant is constant along the family. Turning agreement of all finite type invariants into an actual isotopy is exactly what the claim that these invariants classify knots provides. Without the hypothesis, the result is a statement about the knot types themselves: a twist family with finitely many types is constant. A direct proof would need knot invariants that separate the members of twist families, or arguments from 3-manifold topology. Neither can be obtained from the Markov-move definitions.

```lean
/-- The closure of the braid word `σ_i^(2k) · c` on `n` strands: `c` with `k` full twists
inserted between strands `i` and `i+1`. -/
def twistKnot (n i : ℕ) (c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k) (i, true) ++ c)

/-- A full-twist family of knots with only finitely many isotopy types is constant. -/
def Result : Prop :=
  ∀ (n i : ℕ) (c : BWord), i + 1 < n → IsKnotWord (n, c) →
    (∃ N : ℕ, ∀ k, ∃ j < N, Isotopic (twistKnot n i c k) (twistKnot n i c j)) →
    ∀ k, Isotopic (twistKnot n i c k) (twistKnot n i c 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches `Result`. It assumes `i+1<n`, that the closure of `c` is a knot, and that the family `twistKnot n i c k` has only finitely many Markov classes. It concludes that every member is isotopic to the k=0 member. It claims nothing more, and "either one type or infinitely many" is the same statement.
- **FROM_WILD (NO):**
  - The only real math in steps 1–6 is the standard Dean–Trapp fact. A Vassiliev invariant of degree ≤ m is a polynomial of degree ≤ m along any twist sequence. A bounded polynomial is constant. Using this to show that finite-type invariants can't tell twist-family members apart is a known technique, usually used to show that some invariant is *not* of finite type.
  - The hypothesis then turns "all finite-type invariants agree" into "isotopic" for one specific kind of pair: members of a single twist family. Nothing else from it is used, so it is applied in a narrow, instantiated way.
  - The result itself is expected to hold without the hypothesis. The added twist circle goes around two strands of a braid, which run in the same direction, so its linking number with the knot is 2. It is not a meridian and does not split off. Classical twisting results (Kouno–Motegi–Shibuya, "Twisting and knot types", J. Math. Soc. Japan 1992; Mathieu; and the later Aït-Nouh–Matignon–Motegi work) say that twisting a knot about such an unknotted circle gives infinitely many knot types. If so, the "finitely many types" premise is never satisfied and `Result` is vacuously true.
  - Caveat: my searches did not bring up the exact statement of the Kouno–Motegi–Shibuya theorem, so that part relies on my memory of the literature. Even without it, the hypothesis is only used in this narrow, specialised way, so FROM_WILD is NO either way.
- **NOVELTY:** Being polynomial along twist sequences is Dean/Trapp (1994), and Eisermann restates it. The "a twist family is infinite" side is classical twisting theory. The only new part is joining the two with the classification hypothesis, which is routine. Not worth keeping.
- **Searches:**
  1. KMS "Twisting and knot types": found only related Motegi et al. papers.
  2. Trapp twist sequences + Vassiliev: confirmed the polynomial-on-twist-sequences criterion.
  3. Twisting along an unknotted circle → infinitely many knots: found related results, not the exact theorem.

Sources:
- [Eisermann, geometric characterization of Vassiliev invariants (cites Dean/Trapp)](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/geomchar.pdf)
- [Trapp, Twist sequences and Vassiliev invariants, JKTR (World Scientific)](https://worldscientific.com/doi/10.1142/S0218216594000289)
- [Chrisman, Twist lattices (attributes twist sequences to Dean/Trapp)](https://arxiv.org/pdf/0908.1538)
- [Aït-Nouh–Matignon–Motegi, Knots obtained by twisting unknots](https://math.utep.edu/faculty/manouh/twisted_unknots.pdf)
- [Aït-Nouh–Matignon–Motegi, Geometric types of twisted knots](https://ambp.centre-mersenne.org/item/10.5802/ambp.213.pdf)
- [Tokyo J. Math. abstract on twisting and knot types (Kouno–Motegi–Shibuya line)](https://projecteuclid.org/euclid.tjm/1270128987)
- [Twist families and L-space knots, AGT 16-3](https://msp.org/agt/2016/16-3/agt-v16-n3-p16-p.pdf)
- [Brunnian links are determined by their complements (cites Mathieu)](https://arxiv.org/pdf/math/9912006)
