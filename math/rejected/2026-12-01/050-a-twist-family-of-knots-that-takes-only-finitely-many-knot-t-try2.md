# A twist family of knots that takes only finitely many knot types is constant

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [050-a-twist-family-of-knots-that-takes-only-finitely-many-knot-t-try2.lean](050-a-twist-family-of-knots-that-takes-only-finitely-many-knot-t-try2.lean)

## Result

Take a knot presented as a closed braid β on n strands, and two adjacent strands i, i+1. For k = 0, 1, 2, … let K_k be the closure of σ_i^{±2k}·β. So K_k is β with k full twists of those two strands inserted at the base point. Conjugation can move any insertion point to the base point, so this loses no generality.

The result: if the knots K_0, K_1, K_2, … fall into only finitely many isotopy classes, then the twisting has no effect, and every K_k is isotopic to K_0.

## How it follows from the hypothesis

1. Every word σ_i^{2r}·σ_i^{2k}·β is a knot word, and so is every crossing flip of it. Inserting σ_i² does not change the strand permutation (swap² = 1). A flip changes only signs, so it keeps the permutation and validity.
2. Fix an invariant v of order ≤ m and set f(k) = v(K_k). Define the ladder cube C_r(k) as the alternating sum of v over all flips of the crossings at positions 1, 3, …, 2r−1 (the second letter of each of the first r blocks σ_iσ_i) in σ_i^{2r}·σ_i^{2k}·β.
3. Splitting the cube on its last crossing 2r+1 gives C_{r+1}(k) = C_r(k+1) − C_r(k). If that crossing is not flipped, the word is literally σ_i^{2r}·σ_i^{2(k+1)}·β. If it is flipped, the block becomes σ_iσ_i⁻¹, and one cancellation move turns the word into the corresponding flip of σ_i^{2r}·σ_i^{2k}·β. Invariance makes the two values equal.
4. So C_r is the r-th forward difference of f. The finite type condition, applied to the m+1 crossings of the cube, gives C_{m+1} = 0. Hence Δ^{m+1} f = 0.
5. Finitely many isotopy types in the family means f takes finitely many values, so f is bounded.
6. A bounded function on ℕ whose (m+1)-th difference vanishes is constant. The proof is by induction on m: Δf is bounded, so by induction it equals a constant c; then f(k) = f(0) + kc, and boundedness forces c = 0.
7. So every finite type invariant takes the same value on K_k and on K_0. The hypothesis then makes them isotopic.

## Why the hypothesis is needed

Steps 1 to 6 show only that every finite type invariant is constant along such a family. Turning "all finite type invariants agree" into an actual isotopy is exactly the wild claim. No other step produces an isotopy between different members of the family.

The usual route to statements of this shape is 3-manifold topology: Dehn filling on the complement of the knot together with the circle around the two twisted strands. None of that is used here. The derivation is purely combinatorial: under the hypothesis, the fact that Vassiliev invariants are polynomial in the twist number is enough to rule out any non-constant twist family with finitely many types.

```lean
/-- The braid word `σ_i^{±2k} · w`: the knot `w` with `k` full twists of the adjacent
strands `i` and `i+1` inserted at the base point. -/
def twisted (i : ℕ) (b : Bool) (w : BWord) (k : ℕ) : BWord :=
  List.replicate (2 * k) (i, b) ++ w

/-- If the twist family `K_k = closure(σ_i^{±2k} w)`, `k = 0, 1, 2, ...`, meets only finitely
many knot types, then every `K_k` is isotopic to `K_0`. -/
def Result : Prop :=
  ∀ (n i : ℕ) (b : Bool) (w : BWord), IsKnotWord (n, w) → i + 1 < n →
    (∃ F : Finset ℕ, ∀ k, ∃ j ∈ F, Isotopic (n, twisted i b w k) (n, twisted i b w j)) →
    ∀ k, Isotopic (n, twisted i b w k) (n, w)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: not worth keeping.** Without the hypothesis, this Result is already known to be true, because its premise can never hold.

**1. Match.** The headline, "a twist family of knots that takes only finitely many knot types is constant", is broader than the Lean statement. In the literature a "twist family" means twisting K along any unknotted circle c disjoint from K, including circles with linking number 0 or 1. Result only covers one case: c encircles two adjacent strands of a closed braid. Those strands run the same way, so lk(c, K) = ±2. The body text does say this, but the headline overclaims. Since I'm unsure, the answer is NO.

**2. From the wild part.** The circle around strands i and i+1 has linking number ±2 with K. That rules out the two cases where twisting does nothing:
- **Meridian:** a meridian would need linking number ±1.
- **Split:** the circle cannot be split from K, and K cannot sit in a ball missing c, because both would need linking number 0.

From memory, Kouno–Motegi–Shibuya ("Twisting and knot types", J. Math. Soc. Japan 1992) proved that if c is neither a meridian nor split from K, the twist family {K_n} contains infinitely many knot types. I could not pull up the exact theorem statement. Ikeda (Tokyo J. Math. 1993) cites them for the related fact that twisting changes the knot type. If that theorem holds, the premise "finitely many types" (the Finset F) is never satisfied by any knot word, and Result is vacuously true with no hypothesis at all.

The Lean proof still uses the hypothesis to close the argument, so its use isn't trivial on its face. But the truth of Result does not depend on the wild claim. Steps 1–6 just show that Vassiliev invariants are polynomial in the number of twists, which is standard.

The note's own framing gives this away: it says the "usual route" is 3-manifold topology. That route is exactly the known theorem that settles the statement outright.

**3. Novelty.** The underlying statement is classical (Kouno–Motegi–Shibuya and follow-ups such as Mathieu's work on twisted unknots). Twist families are also used routinely, for example in Motegi's L-space paper.

Searches: "Kouno Motegi Shibuya twisting and knot types infinitely many knot types twisting unknotted circle".

Sources:
- [Ikeda, Tokyo J. Math (cites Kouno–Motegi–Shibuya)](https://projecteuclid.org/euclid.tjm/1270128987)
- [Motegi, L-space surgery and twisting operation (arXiv)](https://arxiv.org/abs/1405.6487)
- [AGT v16 n3 p16](https://msp.org/agt/2016/16-3/agt-v16-n3-p16-p.pdf)
- [Torus knots that cannot be untied by twisting](https://arxiv.org/pdf/math/0102208)
- [On composite twisted unknots (AMS)](https://www.ams.org/journals/tran/1997-349-11/S0002-9947-97-01627-9)
- [Finite type invariant (Wikipedia)](https://en.wikipedia.org/wiki/Finite_type_invariant)
