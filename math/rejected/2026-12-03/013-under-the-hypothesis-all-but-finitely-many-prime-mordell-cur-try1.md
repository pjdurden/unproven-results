# Under the hypothesis, all but finitely many prime Mordell curves y² = x³ + p have rank at most 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [013-under-the-hypothesis-all-but-finitely-many-prime-mordell-cur-try1.lean](013-under-the-hypothesis-all-but-finitely-many-prime-mordell-cur-try1.lean)

## Result
For a prime p, let E_p be the Mordell curve y² = x³ + p over ℚ. If the hypothesis holds, then E_p has Mordell–Weil rank at most 21 for every prime p outside a finite set. In Lean, the set of primes p with rank(E_p) > 21 is finite.

## How it follows from the hypothesis
1. **E_p is elliptic.** For any k, the discriminant of y² = x³ + k is −432k² (lemma `mordell_Δ`). When k = p this is nonzero, so it is a unit. So the hypothesis applies to E_p.
2. **Every bad prime is tied to a curve in S.** Let S be the finite set the hypothesis provides. Each prime p with rank(E_p) > 21 gives a curve E ∈ S and a change of variables C with E_p = C • E. So the set of bad primes lies inside the union, over E ∈ S, of the sets T_E = {p prime : E_p is ℚ-isomorphic to E}.
3. **The discriminant scales by a twelfth power.** Suppose E_q = D • E_p for some change of variables D with scaling unit u. Then Δ(E_q) = u⁻¹² Δ(E_p). This gives q² = w¹² p² with w = u⁻¹ ≠ 0 (lemma `mordell_prime_eq`).
4. **A p-adic valuation rules out p ≠ q.** Suppose p ≠ q and take p-adic valuations of both sides. The left side has valuation 2·v_p(q) = 0. The right side has valuation 12·v_p(w) + 2. The equation 0 = 12x + 2 has no integer solution, so p = q.
5. **Each T_E has at most one element.** If p and q are both in T_E, then E_p = C • E and E_q = D • E. Hence E_q = (D C⁻¹) • E_p, and steps 3 and 4 give p = q. A finite union of sets with at most one element each is finite. Any subset of it is finite too.

## Why the hypothesis is needed
Nothing unconditional bounds the ranks of the curves y² = x³ + p as p runs over the primes. Whether ranks in families like this are bounded is open, and Mathlib cannot compute the rank of any curve. What rules out infinitely many high-rank curves in this family is the hypothesis's finiteness statement. Steps 3 to 5 add the fact that different primes give non-isomorphic curves.

```lean
/-- The Mordell curve `y² = x³ + k` over `ℚ`. -/
def mordell (k : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, k⟩

/-- Only finitely many primes `p` give a Mordell curve `y² = x³ + p` of rank greater than 21. -/
def Result : Prop :=
  Set.Finite {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (mordell (p : ℚ))}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**1. MATCH.** The English claim says the set of primes p for which y² = x³ + p has rank above 21 is finite. That is exactly what `Result` states, and it claims nothing more.

**2. FROM_WILD.** NO, for two reasons.

(a) **It's just a special case of the hypothesis.** The hypothesis says that, up to isomorphism, only finitely many curves have rank above 21. The proof uses that once, then adds a routine fact: curves y² = x³ + p for different primes p are never isomorphic, because the discriminant −432p² changes only by twelfth powers under a change of variables. So the result is the hypothesis applied to one family plus a standard bookkeeping step. It doesn't use anything deep in the hypothesis. The rules say to answer NO for an instantiation or special case.

(b) **The result very likely holds without the hypothesis.** The curve y² = x³ + k has a rational 3-isogeny to y² = x³ − 27k. Bounding the rank with descent along that isogeny gives a ceiling that depends only on the number of prime factors of 6k (see Cohen–Pazuki, "Elementary 3-descent with a 3-isogeny"). For k = p prime, that number is at most 3, so the bound is a small absolute constant, well below 21. If so, the set in `Result` is empty and the proof never needs the hypothesis. My two searches didn't turn up an explicit statement of this ω(k)-type bound, so (b) rests on the standard descent argument rather than a quoted theorem. Reason (a) is enough for NO on its own.

The write-up says "nothing unconditional bounds the ranks" of these curves. That is misleading: isogeny descent bounds the rank for each prime p, uniformly across all primes.

**3. NOVELTY.** KNOWN. That rank is invariant under isomorphism, and that the hypothesis implies finiteness for any family of pairwise non-isomorphic curves, are both standard. Rank bounds for Mordell curves via 3-isogeny descent are classical (Cohen–Pazuki; the Bhargava–Elkies–Shnidman paper on 3-isogeny Selmer groups of y² = x³ + k). The searches also found Rose's paper on the related family y² = x³ + px, whose title says its ranks are at most two. Searches run: "rank of Mordell curve y^2=x^3+k bounded by number of prime divisors of k 3-isogeny descent" and "rank of y^2 = x^3 + p prime Mordell curve at most".

Sources:
- [Cohen–Pazuki, Elementary 3-descent with a 3-isogeny](https://arxiv.org/pdf/0903.4963)
- [Bhargava–Elkies–Shnidman, 3-isogeny Selmer groups of y² = x³ + k](https://arxiv.org/pdf/1610.05759)
- [Rose, On a class of elliptic curves with rank at most two](https://www.ams.org/mcom/1995-64-211/S0025-5718-1995-1297476-3/)
- [OEIS A031507](https://oeis.org/A031507)
- [Park–Poonen–Voight–Wood](https://arxiv.org/abs/1602.01431)

**Verdict:** Not worth keeping. It's a special case of the hypothesis with a trivial step added, and it's very likely true unconditionally.
