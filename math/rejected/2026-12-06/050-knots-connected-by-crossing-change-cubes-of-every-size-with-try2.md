# Knots connected by crossing-change cubes of every size with a nonzero signed count are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [050-knots-connected-by-crossing-change-cubes-of-every-size-with-try2.lean](050-knots-connected-by-crossing-change-cubes-of-every-size-with-try2.lean)

## Result

Take two knots K and K′. Suppose that for every m there is a braid diagram D (of any knot) and a set S of m+1 crossings of D with this property: each of the 2^(m+1) ways of changing a subset T ⊆ S of those crossings gives a diagram of K or a diagram of K′, and the signed count Σ (−1)^|T| over the subsets T that give K′ is not zero. Then K and K′ are isotopic.

The simplest case is a Brunnian crossing change. Changing all of S turns K into K′, and changing any proper subset of S leaves K unchanged. If K can be turned into K′ this way with arbitrarily many crossings, then K = K′. Other patterns are also covered. Any mixture of K and K′ among the resolutions works, as long as the K′ resolutions are not balanced between even and odd |T|.

## How it follows from the hypothesis

1. Changing crossings does not change which strand goes to which position, so the strand permutation stays the same. It also does not change which generators are used. So every resolution `flipAt T w` of a knot word is again a knot word (`map_fst_flipAt`, `strandPerm_flipAt`, `valid_flipAt`, `isKnotWord_flipAt`).
2. If S is nonempty, then Σ_{T⊆S} (−1)^|T| = 0 (`sum_powerset_sign`). To see this, split the subsets by whether they contain a chosen element a ∈ S. The two halves cancel.
3. Fix an invariant v of finite type of order m. Take the diagram D, the set S with |S| = m+1, and the family A from the premise for this m. By step 1, every resolution is a knot word. So v takes the value v(K′) on resolutions in A and v(K) on all the others. Each term of the vanishing alternating sum can therefore be written as (−1)^|T| v(K) + [T∈A] (−1)^|T| (v(K′) − v(K)).
4. By step 2, the first part adds up to 0. The second part adds up to (Σ_{T∈A} (−1)^|T|)(v(K′) − v(K)). The finite type condition says the whole sum is 0. The signed count is nonzero, so v(K) = v(K′).
5. This holds for every order m and every finite type invariant v. The hypothesis then gives that K and K′ are isotopic.

## Why the hypothesis is needed

Without the hypothesis, steps 1 to 4 only show that K and K′ agree on every Vassiliev invariant. Nothing else in the argument produces an isotopy. Here is what the hypothesis-free statement would say in the special case where K′ is the unknot and the change is Brunnian: a knot that can be undone by a Brunnian crossing change of every size must be trivial. Whether that is true is not known. The premise is a combinatorial condition on diagrams and cannot obviously be met only trivially. A twist family whose knot types repeat periodically cannot occur at all, but no such obstruction is known here. Arbitrarily large Brunnian cubes from a nontrivial knot to the unknot are not known to be impossible.

```lean
/-- The crossings `S` of the knot diagram `r` form a "resolution cube" between `p` and `q`:
every resolution of `S` is a diagram of `p` or of `q`, the ones in `A` give `q`, and the
signed count of `A` is nonzero. -/
def ResolvesBetween (p q r : ℕ × BWord) (S : Finset ℕ) (A : Finset (Finset ℕ)) : Prop :=
  IsKnotWord r ∧ (∀ j ∈ S, j < r.2.length) ∧ A ⊆ S.powerset ∧
  (∀ T ∈ S.powerset, T ∈ A → Isotopic (r.1, flipAt T r.2) q) ∧
  (∀ T ∈ S.powerset, T ∉ A → Isotopic (r.1, flipAt T r.2) p) ∧
  (∑ T ∈ A, (-1 : ℚ) ^ T.card) ≠ 0

/-- Two knots joined by resolution cubes of every dimension are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ m : ℕ, ∃ (r : ℕ × BWord) (S : Finset ℕ) (A : Finset (Finset ℕ)),
      S.card = m + 1 ∧ ResolvesBetween p q r S A) →
    Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English text says what `Result` says. For every m there is a knot diagram r and m+1 crossings S. Every resolution `flipAt T r` is isotopic to q when T ∈ A and to p otherwise. The signed count Σ_{T∈A}(−1)^|T| is nonzero. The conclusion is that p and q are isotopic. The English adds nothing beyond this.

**From the wild part: no.**
- **It is a special case of the hypothesis.** Steps 1–4 only show, with elementary algebra, that the premise forces p and q to agree on every finite-type invariant (Σ_{T⊆S}(−1)^|T| = 0, then pull out the constant term). After that the hypothesis is applied once, to a smaller set of knot pairs. The wild content, that Vassiliev-equivalence implies isotopy, is used as is and never strengthened or changed. This is a special case, so the answer is NO.
- **It is close to a restatement.** Ohyama's n-triviality and its development by Gusarov, Habiro and Ng–Stanford relate "Vassiliev invariants agree up to order n" to "related by n independent families of crossing changes". So the "resolution cube for every m" premise is essentially another way of saying "agree on all Vassiliev invariants". The Result is therefore roughly a reformulation of the hypothesis, not a new consequence.
- **The "why the hypothesis is needed" section overstates what is open.** It says that "arbitrarily large Brunnian cubes from a nontrivial knot to the unknot are not known to be impossible." But Howards–Luecke prove that a nontrivial knot of genus g is not *strongly n-trivial* for any n ≥ 3g−1. Strongly n-trivial means one diagram with n+1 chosen crossings such that every nonempty set of changes among them unknots it. In the Result's notation that is p = K, q = unknot, A = all nonempty T, with signed count −1. So that subcase of the Result is already a theorem and needs no hypothesis. It is not exactly the user's "all of S gives K′, every proper subset gives K" pattern. After re-basing r at flipAt S r, that pattern becomes an unknot diagram whose nonempty changes all give K, which is the mirror arrangement. Still, the claim that this kind of statement is wide open is misleading.

**Novelty.** The framework of crossing-change cubes, n-trivial knots and Vassiliev invariants is classical (Ohyama, Gusarov, Habiro, Ng–Stanford, Howards–Luecke). Howards–Luecke note that, by Gusarov and Ng–Stanford, the conjecture that only the unknot is n-trivial for all n reduces to the question of whether Vassiliev invariants detect the unknot. That is the same reduction this submission makes.

Searches: "Ohyama n-trivial knots Vassiliev invariants crossing changes Stanford pure braid lower central series"; I then read the arXiv abstract of math/0004183.

Not worth keeping: it is a repackaged special case of the hypothesis, and one of its showcase subcases is already proven without it.

Sources:
- [Howards–Luecke, Strongly n-trivial knots (arXiv math/0004183)](https://arxiv.org/abs/math/0004183)
- [ar5iv version](https://ar5iv.arxiv.org/html/math/0004183)
- [arXiv math.GT/9807161 (n-trivial ⇔ order <n invariants vanish, after Ohyama)](https://arxiv.org/pdf/math.GT/9807161)
- [arXiv math/0703786 (C_n-moves and Vassiliev invariants)](https://arxiv.org/pdf/math/0703786)
- [Ohyama lecture notes, Kobe](https://da.lib.kobe-u.ac.jp/da/kernel/81001065/81001065.pdf)
- [Finite type invariant, Wikipedia](https://en.wikipedia.org/wiki/Finite_type_invariant)
