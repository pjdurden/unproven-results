# Two full-twist knot families that agree for all large twist numbers agree for every twist number

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [050-two-full-twist-knot-families-that-agree-for-all-large-twist-try2.lean](050-two-full-twist-knot-families-that-agree-for-all-large-twist-try2.lean)

## Result
Take two closed braids whose closures are knots: `c` on `n` strands and `d` on `n'` strands. Insert `k` full twists, `σ_i^(2k)`, between strands `i` and `i+1` of `c`, and `k` full twists `σ_{i'}^(2k)` between strands `i'` and `i'+1` of `d`. This gives two families of knots indexed by `k`. Suppose the k-th members of the two families are isotopic for every `k ≥ K₀`. Then the k-th members are isotopic for every `k`. In particular (`k = 0`), the closures of `c` and `d` are isotopic.

Geometrically, adding `k` full twists is `1/k` surgery on an unknotted circle that links the knot twice. So the statement says that if two knots, each twisted around its own circle, give the same knots for all large twist numbers, then the two original knots were already the same. Nothing about the large-twist members obviously controls the small ones, which is why this is surprising.

## How it follows from the hypothesis
1. (`rep_succ2`, `strandPerm_*`, `knot_of_prefix`, `knot_twist`) A full twist `σ_iσ_i` acts trivially on strands. So does a cancelled pair `σ_i⁻¹σ_i`. Every member of a twist family is therefore a knot word, and so is every word obtained from one by changing crossings inside the twist region.
2. (`twF`, `cntF`, `twF_iso`) Write the twist region as `K` blocks `[(i, b_r), (i, true)]`. If `b_r = false`, the block cancels by a `Step.cancel` move, with the rest of the twist region as prefix. If `b_r = true`, the block moves into the suffix and the induction continues. So the word with block choices `b` is Markov equivalent to the family member with exponent equal to the number of unflipped blocks.
3. (`flipAt_append`, `flipRep`, `flipTwist`, `cnt_card`) Let `T` be a set of even positions below `2K`. Changing the crossings at `T` in `σ_i^(2K)·c` gives exactly the block word with `b_r = (2r ∉ T)`, followed by `c` unchanged. The number of unflipped blocks is `K - |T|`.
4. (`v_flip`) So for any knot invariant `v`, the value of `v` on the resolution at `T` equals `v` of the family member with exponent `K - |T|`.
5. (`step_down`) Fix a finite type invariant `v` of order `m`. Take `K = k + m + 1` and `S = {0, 2, …, 2m}`, so `|S| = m + 1`. Apply the finite type condition to both families at exponent `K` and subtract the two sums. For every `T ⊊ S` the exponent `K - |T|` is greater than `k`. So if the two families have equal `v` values at all exponents above `k`, every term with `T ≠ S` vanishes. Only `(-1)^(m+1)·(v(fam₁ k) - v(fam₂ k))` remains, which forces `v(fam₁ k) = v(fam₂ k)`.
6. (`main`) Run a downward induction from the range `k ≥ K₀`, where the members are isotopic and so `v` agrees. This shows that every finite type invariant takes the same value on the k-th members of the two families, for every `k`. The Hypothesis then turns this agreement into isotopy, for every `k`.

## Why the hypothesis is needed
Steps 1 to 5 only show that finite type invariants cannot distinguish the k-th members once the large members are isotopic. That is a statement about invariants, not about knots. Getting to isotopy of the k-th members, and in particular of the original knots `c` and `d`, means going from "all finite type invariants agree" to "isotopic". That is exactly the Hypothesis, and no unconditional result supplies it. Without it, eventual agreement of two twist families gives no information about small twist numbers: two different knots twisted along different circles could in principle produce the same knots for all large `k`, and ruling that out in general needs geometric input (for example Dehn filling rigidity) that is not available here.

```lean
/-- The closure of `σ_i^(2k) · c` on `n` strands: `c` with `k` full twists inserted
between strands `i` and `i+1`. -/
def twistKnot (n i : ℕ) (c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k) (i, true) ++ c)

/-- Two full-twist families of knots that are isotopic termwise for all large twist
numbers are isotopic termwise for every twist number (in particular at `k = 0`). -/
def Result : Prop :=
  ∀ (n i n' i' : ℕ) (c d : BWord), i + 1 < n → IsKnotWord (n, c) →
    i' + 1 < n' → IsKnotWord (n', d) →
    (∃ K : ℕ, ∀ k, K ≤ k → Isotopic (twistKnot n i c k) (twistKnot n' i' d k)) →
    ∀ k, Isotopic (twistKnot n i c k) (twistKnot n' i' d k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English matches the Lean statement. Both say: for knot words (n,c) and (n′,d), with valid twist positions i and i′, if the closures of σ_i^(2k)·c and σ_{i′}^(2k)·d are Markov-equivalent for every k ≥ K, then they are equivalent for every k. The English adds a surgery interpretation (1/k surgery on a circle that links the knot twice), but that is only commentary and the formal claim does not go beyond the Lean. Isotopy here is oriented, which is consistent on both sides.
- **FROM_WILD: NO.**
  - **Most of the argument is already known.** Steps 1–5 are the Dean–Trapp twist-sequence argument: a Vassiliev invariant of order m is a polynomial of degree at most m in the twist number. Two polynomials that agree for all large k agree for every k. That part is standard and does not need the Hypothesis.
  - **The Hypothesis only enters at the end.** It is applied exactly as stated ("all finite type invariants agree ⇒ isotopic") to the k-th members. So the Result is a direct corollary of the Hypothesis plus a known lemma. It says nothing new about the wild part itself.
  - **The Result does not seem to need the Hypothesis to be true.** Its conclusion is a geometric rigidity statement that looks reachable with known tools. Suppose K∪c is hyperbolic. By Thurston's hyperbolic Dehn surgery theorem, for large k the core of the filled circle is the unique shortest geodesic in the complement of K_k. An isometry between the complements of K_k and K′_k then maps the circle exteriors to each other while preserving the −1/k slopes for infinitely many k. That forces the meridian slopes to match, and Gordon–Luecke then gives K ≅ K′. Non-hyperbolic cases (Seifert, toroidal, or trivial families with wrapping number 0 or 1) look like case analysis. Finiteness results for twist families point the same way: for wrapping number at least 2, a given K_n recurs as K_m for only finitely many m.
  - **The proposer's claim is too strong.** The writeup says geometric input like Dehn filling rigidity "is not available here". It is not available inside the formal model, but it is available in mathematics. So the truth of the Result likely does not depend on the wild conjecture.
  - **One caveat.** The geometric argument naturally gives unoriented equivalence. Oriented isotopy may need extra work, because whether Vassiliev invariants detect knot orientation (invertibility) is itself open. That is a small gap, not a reason to count the Result as depending on the wild part. Since I'm unsure here, I answer NO, following your rule.
- **NOVELTY: NOT FOUND.**
  - **Searches:** (a) "twist families of knots isotopic for infinitely many twists implies original knots isotopic"; (b) "Vassiliev invariants polynomial in number of twists twist sequence finite type".
  - **Exact statement:** I found no paper stating "eventually isotopic twist families are isotopic for every k", either conditionally or unconditionally.
  - **Known ingredients:** Dean–Trapp polynomiality on twist sequences, as described by Eisermann. Also the twist-family work of Kouno–Motegi–Shibuya and Lee: crossing numbers grow without bound, and only finitely many m have K_m ≅ K_n when wrapping number is at least 2.
- **Verdict:** Not worth keeping as evidence for the wild hypothesis. It is the standard polynomial-interpolation trick followed by a direct application of the Hypothesis. The conclusion is probably provable unconditionally, at least up to orientation, with hyperbolic Dehn filling and Gordon–Luecke.

Sources:
- [Eisermann, geometric characterization of Vassiliev invariants (Dean–Trapp twist sequences)](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/geomchar.pdf)
- [Twist sequences / World Scientific (Trapp)](https://worldscientific.com/doi/10.1142/S0218216594000289)
- [Lee, twist families (arXiv 2404.05308)](https://arxiv.org/html/2404.05308v1)
- [Seifert vs slice genera in twist families (arXiv 1705.10373)](https://ar5iv.arxiv.org/html/1705.10373)
- [Twist families of L-space knots (arXiv 1506.04455)](https://arxiv.org/pdf/1506.04455)
- [Finite type invariant ,  Wikipedia](https://en.wikipedia.org/wiki/Finite_type_invariant)
