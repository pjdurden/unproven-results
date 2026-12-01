# Under the hypothesis, elliptic curves of rank above 21 have potentially good reduction at every large prime

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [013-under-the-hypothesis-elliptic-curves-of-rank-above-21-have-p-try2.lean](013-under-the-hypothesis-elliptic-curves-of-rank-above-21-have-p-try2.lean)

## Result
There is a single bound N with the following property. Let E be any elliptic curve over ℚ with Mordell–Weil rank greater than 21. Then for every prime p > N, p does not divide the denominator of the j-invariant j(E). So j(E) is p-integral at every prime p > N. For elliptic curves over ℚ, p-integrality of j is the usual criterion for potentially good reduction at p. So every curve of rank above 21 has potentially good reduction at all primes beyond one fixed bound. In particular, these curves can never have multiplicative reduction at a prime p > N, not even after a twist.

## How it follows from the hypothesis
1. The hypothesis gives a finite set S of Weierstrass curves. Every elliptic curve of rank above 21 is C • E for some E in S and some admissible change of variables C.
2. Each curve E is sent to a positive integer `jDen E`. This is the denominator of j(E) when E is elliptic, and 1 otherwise (`jDen_pos`, `jDen_eq`). Set N to be the product of `jDen E` over E in S. N is positive.
3. Take W elliptic of rank above 21, and write W = C • E with E in S. Then E = C⁻¹ • W, so E is also elliptic.
4. The j-invariant does not change under a change of variables (Mathlib's `variableChange_j`). So j(W) = j(E), and the denominator of j(W) equals `jDen E`, which divides N.
5. If a prime p divided the denominator of j(W), then p would divide N, so p ≤ N. Hence no prime p > N divides it.

## Why the hypothesis is needed
The Result limits where curves of rank above 21 can have bad reduction. To prove it outright, you would have to rule out an infinite supply of such curves whose j-invariants have denominators with arbitrarily large prime factors. For example, a family of rank-22 curves with multiplicative reduction at primes going to infinity would break it. Nothing known about ranks excludes this, and Mathlib has no information at all about which curves have large rank. In the proof, the finiteness in the hypothesis is the one ingredient that turns the qualitative statement "finitely many isomorphism classes" into the arithmetic bound N. The other ingredient is that j is invariant under isomorphism.

```lean
/-- Every elliptic curve over `ℚ` of rank greater than 21 has `j`-invariant whose denominator
has no prime factor beyond a fixed bound `N`; equivalently such curves have potentially good
reduction at every prime `p > N`. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], (21 : Cardinal) < mwRank W →
    ∀ p : ℕ, p.Prime → N < p → ¬ (p ∣ W.j.den)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English and the Lean Result say the same thing. Both say there is one bound N such that no prime p > N divides den j(W) for any elliptic W of rank > 21. The English also mentions potentially good reduction and "no multiplicative reduction at p > N". Those are the standard readings of p-integral j over ℚ (v_p(j) ≥ 0 ⇔ potentially good reduction), so they add nothing beyond the Lean statement. The formalization is fine: the rank is the ℤ-rank of the full point group, and isomorphism is modelled by the VariableChange action.

**From the wild part.** The proof uses the hypothesis only in a trivial way. It takes "finitely many isomorphism classes" and loses almost all of it. Any finite set of curves gives finitely many j-invariants. Any finite set of rationals has denominators divisible by only finitely many primes. That is the whole argument. The only other ingredient is that j is invariant under isomorphism, which is standard. The Result is a much weaker special case of the hypothesis. The same step works for any statement of the form "finitely many curves have property P", so it does nothing specific to rank or to boundedness. It says nothing new about ranks. It only restates "finite" as "finitely many bad primes for j". The note "Mathlib has no information about large rank" just explains why the statement can't be proved outright. It doesn't make the deduction interesting.

**Novelty.** I ran one search, "Park Poonen Voight Wood heuristic finitely many elliptic curves rank greater than 21 consequences j-invariant", and opened none of the results. None of the snippets state this j-denominator corollary. I still put KNOWN because the step is too obvious for anyone to publish separately: finite set ⇒ bounded j-denominators. The heuristic itself is from Park–Poonen–Voight–Wood, JEMS 2019: https://arxiv.org/abs/1602.01431, with summary slides at https://math.mit.edu/~drew/vantage/PoonenSlides.pdf.

**Verdict:** not worth keeping. It is a trivial weakening of the hypothesis.

Sources:
- [arXiv 1602.01431 – A heuristic for boundedness of ranks of elliptic curves](https://arxiv.org/abs/1602.01431)
- [Poonen VaNTAGe slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [ar5iv version](https://ar5iv.arxiv.org/html/1602.01431)
