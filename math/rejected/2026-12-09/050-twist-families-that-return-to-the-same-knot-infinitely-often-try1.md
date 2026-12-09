# Twist families that return to the same knot infinitely often are constant

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [050-twist-families-that-return-to-the-same-knot-infinitely-often-try1.lean](050-twist-families-that-return-to-the-same-knot-infinitely-often-try1.lean)

## Result
Take a knot given as a closed braid word `r` on `n` strands, and a generator index `i` with `i + 1 < n`. For each `k`, let `x_k` be the knot word `σ_i^{2k} · r`, which is `r` with `k` full twists added on strands `i` and `i+1`. Suppose `x_k` is isotopic to `x_0 = r` for infinitely many `k`. Then `x_k` is isotopic to `r` for every `k`.

So a twist family cannot come back to its starting knot infinitely often unless it never leaves it.

## How it follows from the hypothesis
1. **Knot words.** Each `x_k` is a knot word, because `swap(i, i+1)^(2k) = 1` leaves the strand permutation unchanged (`perm_twist`, `knot_twist`). Being a knot word depends only on the list of generator indices, and changing crossings leaves those indices alone. So every crossing change of a knot word is again a knot word (`fst_mapIdx`, `knot_of_fst`, `knot_flip`).
2. **Index bookkeeping for crossing changes.**
   - Flipping crossings only inside a prefix `L` commutes with appending a suffix (`flip_append`).
   - Flipping position `|L|`, plus positions inside `L`, turns the letter right after `L` into its inverse (`flip_insert`).
3. **The alternating sums are iterated differences.** Fix an invariant `v` and write `f(k) = v(x_k)`. Let `S_N = {0, 2, …, 2N-2}`. Claim: the alternating sum of `v` over the crossing changes of `x_{N+k}` at subsets of `S_N` equals `Δ^N f(k)` (`G_eq`). The proof is by induction on `N`, splitting the powerset sum at `2N` (`Finset.sum_powerset_insert`):
   - Subsets without `2N` give `Δ^N f(k+1)`.
   - Flipping position `2N` turns that twist pair into `σ_i^{-1} σ_i`. One free-cancellation Markov step removes it, and invariance of `v` turns those terms into `-Δ^N f(k)`.
4. **Finite type means the differences vanish.** If `v` has finite type of order `m`, apply `IsFiniteType` to `x_{m+1+k}` with the positions `S_{m+1}`. This gives `Δ^{m+1} f = 0` everywhere.
5. **Constant on the infinite set.** On the infinite set of `k` where `x_k` is isotopic to `r`, invariance gives `f(k) = f(0)`.
6. **Polynomial argument.** Newton's expansion (`shift_eq_sum_fwdDiff_iter`) gives `f(k) = Σ_{j≤m} C(k,j) Δ^j f(0)`. This equals `P(k)` for the rational polynomial `P = Σ_j (Δ^j f(0)/j!) · descPochhammer j`. Then `P - f(0)` has infinitely many roots, so it is zero, and `f` is constant (`poly_const`).
7. **Apply the hypothesis.** So every finite type invariant takes the same value on `x_k` and `r`, and `Hypothesis` gives that `x_k` is isotopic to `r`.

## Why the hypothesis is needed
Without the hypothesis, proving Result means identifying the members of a twist family using real 3-dimensional topology. Nothing of that kind is available from the Markov-move definition of isotopy. The argument only uses the fact that finite type invariants are polynomial along twist families. So they cannot distinguish a family that comes back to the same knot infinitely often from a constant family. The hypothesis is what turns "no finite type invariant tells them apart" into actual isotopy.

```lean
/-- Add `k` full twists `σ_i^2` on strands `i, i+1` in front of the braid word `r`. -/
def twistWord (i k : ℕ) (r : BWord) : BWord := List.replicate (2 * k) (i, true) ++ r

/-- Positions `0, 2, ..., 2N-2`. -/
def Sset : ℕ → Finset ℕ
  | 0 => ∅
  | N + 1 => insert (2 * N) (Sset N)

/-- If a full-twist family of knots returns to its starting knot infinitely often,
then every member of the family is that knot. -/
def Result : Prop :=
  ∀ (n i : ℕ) (r : BWord), i + 1 < n → IsKnotWord (n, r) →
    Set.Infinite {k : ℕ | Isotopic (n, twistWord i k r) (n, r)} →
    ∀ k : ℕ, Isotopic (n, twistWord i k r) (n, r)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The English says what `Result` says and no more. Take a knot word `(n, r)` and an index with `i+1<n`. Let `x_k = σ_i^{2k}·r`. If `x_k` is isotopic to `r` for infinitely many `k`, then it is isotopic to `r` for every `k`. Both the English and the Lean put the twists in front of `r`. Lean needs `i+1<n`, which keeps every `x_k` a valid word on `n` strands, and the English states that condition too.

**FROM_WILD: NO.** Known topology already settles `Result`, so the wild hypothesis isn't needed for it to be true.
- **The setup.** Adding `σ_i^{2k}` to a closed braid is the same as doing `k` full twists along a small unknotted circle `C` around strands `i` and `i+1`. Both strands are braid strands, so they run in the same direction through `C`. That means `lk(K, C) = 2` for every input. `C` is never split from the knot and never acts as a meridian.
- **What is known.** For twist families with linking number at least 2, the genus `g(K_k)` goes to infinity as `|k|` grows. Baker–Motegi cite this, and it goes back to Kouno–Motegi–Shibuya, "Twisting and knot types" (J. Math. Soc. Japan, 1992), which shows such families contain infinitely many knot types.
- **Why that settles it.** A single knot has a single genus, but the genus here grows without bound. So each knot type turns up only finitely often in the family. The premise "isotopic to `r` for infinitely many `k`" is therefore never satisfied, and `Result` is true by that known theorem alone.
- **Caveat.** That argument is about real knots in the 3-sphere. Inside the Lean model it would also need Alexander/Markov (that `Step` really captures isotopy), which is the modelling assumption the Lean file already relies on.
- **What the hypothesis adds.** The proof uses only one property of finite type invariants: they are polynomial in `k` along twist families. That is classical (it's in Stanford's and Trapp's work). The hypothesis then serves as a bridge that turns "no finite type invariant can tell them apart" into isotopy. It's a real use, not a placeholder. But the conclusion it reaches is a vacuous special case of a known theorem, so nothing new is learned about knots.

**NOVELTY: KNOWN.** I didn't find this exact statement in the literature. I'm calling it KNOWN because it follows from known results: twist families with linking number at least 2 contain only finitely many copies of each knot type (Kouno–Motegi–Shibuya; Baker–Motegi), and finite type invariants are polynomial along twist sequences (classical). One caveat: my search turned up the Kouno–Motegi–Shibuya result only through papers that cite it, not the original. The genus statement comes from the search summary of the 2015 Baker–Motegi paper; I didn't open it.

**Verdict: don't keep it.** It's correct but empty. The `Result` describes a situation that never happens for twist families on closed braids.

Search: "Kouno Motegi Shibuya Twisting and knot types twist family mutually distinct linking number".

Sources:
- [Baker–Motegi, twist families of L-space knots (arXiv 1506.04455): genus goes to infinity when linking number > 1](https://pdf.arxiv.org/pdf/1506.04455)
- [Baker–Motegi 2024 (arXiv 2404.05308): Kouno–Motegi–Shibuya gives unbounded crossing number in twist families](https://www.arxiv.org/pdf/2404.05308)
- [Seifert vs slice genera of knots in twist families (Baker–Motegi)](https://ar5iv.arxiv.org/html/1705.10373)
- [Project Euclid citation of Kouno–Motegi–Shibuya](https://projecteuclid.org/euclid.tjm/1270128987)
- [Torus knots that cannot be untied by twisting](https://arxiv.org/pdf/math/0102208)
