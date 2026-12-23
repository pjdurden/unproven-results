# In a twist family, a knot type that recurs infinitely often fills the whole family

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [050-in-a-twist-family-a-knot-type-that-recurs-infinitely-often-f-try2.lean](050-in-a-twist-family-a-knot-type-that-recurs-infinitely-often-f-try2.lean)

## Result
Take a braid word `a ++ c` on `n` strands whose closure is a knot, and pick two adjacent strands `i` and `i+1`. For each `k`, let `K_k` be the closed braid of `a · σ_i^{2k} · c`, which adds `k` full twists between those two strands. If one member `K_j` is isotopic to `K_k` for infinitely many `k`, then every member of the family is isotopic to `K_j`.

So a twist family has only two options. Either each knot type appears in it only finitely often, or the whole family is one knot type. In particular, a twist family that repeats periodically up to isotopy must be constant.

## How it follows from the hypothesis
1. Inserting `σ_i^{2k}` leaves the strand permutation unchanged, because `swap^2 = 1`. It also keeps the word valid, so every `K_k` is a knot word (`knot_tw`). Changing crossings does not affect the permutation or validity either (`fst_flip`, `perm_flip`, `knot_flip`).
2. Free reduction (`red`): start from `a · σ_i^r · (a block of N letters σ_i^{±1}) · c` with `r ≥ N`. Repeated cancellation moves reduce it to `a · σ_i^{r + 2·#(positive letters) − N} · c`.
3. Fix a finite type invariant `v` of order `≤ m`. Set `N = m+1` and `R = 2k + N`, and take the knot word `W = a · σ_i^R · σ_i^{-N} · c` (`knot_W`). Let `S` be the positions of its last `N` letters. Flipping the crossings in a subset `T ⊆ S` gives `a · σ_i^R · (block) · c` (`flipD`, `flipW`). By step 2 this is isotopic to `K_{k+|T|}` (`cnt_eq`).
4. So the finite type condition on `(W, S)` reads `∑_{T⊆S} (-1)^{|T|} v(K_{k+|T|}) = 0`. Grouping the terms by `|T|` gives `∑_j C(N,j)(-1)^j v(K_{k+j}) = 0` (`fd_sum`). Up to sign, this says the `N`-th forward difference of `f(k) = v(K_k)` is zero at every `k` (`fd_zero`).
5. Newton's forward difference expansion then gives `f(x) = ∑_{j<N} C(x,j) Δ^j f(0)`. This is the value at `x` of a polynomial with rational coefficients (`choose_rep`, `poly_of`).
6. If `K_j` is isotopic to `K_k` for infinitely many `k`, invariance gives `f(k) = f(j)` for all those `k`. A polynomial that takes the same value infinitely often is constant, so `f` is constant (`const_of`).
7. So every finite type invariant takes the same value on `K_j` and `K_k`, and the Hypothesis then says they are isotopic (`main`).

## Why the hypothesis is needed
Steps 1 to 6 hold without any assumption. They show that every finite type invariant is constant along such a family. But finite type invariants are not known to separate knots, so on their own these steps say nothing about isotopy. Only the Hypothesis turns "all Vassiliev invariants agree" into "isotopic". Without it, the conclusion is a statement about how knot types are spread through twist families, and proving it would need real topological input, such as 3-manifold arguments about twisting along a circle. The Result is also not equivalent to the Hypothesis, since it only concerns twist families.

```lean
/-- The `k`-th member of a twist family: `k` full twists `σ_i²` are inserted between the
adjacent strands `i` and `i+1` of the braid word `a ++ c`, at the junction of `a` and `c`. -/
def twist (n i : ℕ) (a c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, a ++ List.replicate (2 * k) (i, true) ++ c)

/-- If one member of a twist family of knots is isotopic to infinitely many members,
then it is isotopic to every member. -/
def Result : Prop :=
  ∀ (n i : ℕ) (a c : BWord), IsKnotWord (n, a ++ c) → i + 1 < n →
    ∀ j : ℕ, {k : ℕ | Isotopic (twist n i a c j) (twist n i a c k)}.Infinite →
      ∀ k : ℕ, Isotopic (twist n i a c j) (twist n i a c k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement is the Lean `Result`: K_k is the closure of a·σ_i^{2k}·c with k ≥ 0, and if one member K_j is isotopic to infinitely many members, it is isotopic to all of them. The "periodic family is constant" line is a direct corollary, not an extra claim.
- **Not from the wild part: the Result already follows from known topology, and in fact vacuously.** Inserting σ_i^{2k} is twisting the knot k times along an unknotted circle c that goes around strands i and i+1 of the braid. In a braid all strands point the same way, so lk(K, c) = 2. That makes the wrapping number of c at least 2, so this is a non-trivial twist family in the Kouno–Motegi–Shibuya / Baker–Motegi sense. Kouno–Motegi–Shibuya [Theorem 3.2], as cited by Baker–Motegi (arXiv:2404.05308), says that in a non-trivial twist family each K_n is isotopic to K_m for only finitely many m. So the Result's premise ("isotopic to infinitely many members") never holds for these words, and the Result is true unconditionally.
- **Use of the hypothesis.** The Vassiliev-classification Hypothesis only turns "all finite type invariants agree" into "isotopic" at the end. It is applied to a premise that known mathematics already shows is never met, so its role is decorative.
- **The unconditional part is also known.** Steps 1–6 show that finite type invariants are polynomial in the twist parameter, which is classical (e.g. Trapp, "Twist sequences and Vassiliev invariants", and Stanford). It also doesn't touch the hard part of Conjecture 50: detecting the unknot, or separating knots in general.
- **Overall verdict:** not worth keeping. The conditional result is weaker than an unconditional theorem from 1992, and it is consistent with the conjecture only because the premise never happens. The proof's own "Why the hypothesis is needed" section says the conclusion would need 3-manifold arguments about twisting along a circle. Those arguments already exist, and they give the stronger result.
- **Searches:** "Kouno Motegi Shibuya Twisting and knot types twist family mutually distinct". I fetched arXiv 2404.05308, which quotes "only finitely many integers m such that K_m is isotopic to K_n by [14, Theorem 3.2]" and calls η = 0 or 1 the trivial case. I didn't open KMS Theorem 3.2 itself; I'm relying on Baker–Motegi's citation of it.

Sources:
- [Baker–Motegi, arXiv:2404.05308](https://arxiv.org/html/2404.05308v1)
- [arXiv PDF 2404.05308](https://www.arxiv.org/pdf/2404.05308)
- [Tokyo J. Math abstract on Kouno–Motegi–Shibuya twisting](https://projecteuclid.org/euclid.tjm/1270128987)
- [Primeness of twisted knots (Proc. AMS 1993)](https://www.ams.org/proc/1993-119-03/S0002-9939-1993-1181171-5/)
