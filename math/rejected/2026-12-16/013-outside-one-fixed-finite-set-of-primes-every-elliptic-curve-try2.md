# Outside one fixed finite set of primes, every elliptic curve over Q of rank above 21 has discriminant valuation divisible by 12

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [013-outside-one-fixed-finite-set-of-primes-every-elliptic-curve-try2.lean](013-outside-one-fixed-finite-set-of-primes-every-elliptic-curve-try2.lean)

## Result
There is a finite set `T` of prime numbers, depending on nothing, with the following property: if `W` is an elliptic curve over `Q` whose group of rational points has rank greater than `21`, then for every prime `p` outside `T` the `p`-adic valuation of the discriminant of `W` is divisible by `12`, and in particular is never equal to `1`. Infinitely many primes lie outside `T`, so this is a statement about almost all primes: away from one universal finite set of primes, a high rank curve's discriminant is locally a perfect twelfth power, and such a curve can never have discriminant valuation `1` there.

## How it follows from the hypothesis
1. The hypothesis supplies a finite set `S` of Weierstrass curves such that every elliptic curve `W` with rank above `21` satisfies `W = C • E` for some `E ∈ S` and some admissible change of variables `C`.
2. Define `T` as the union, over `E ∈ S`, of the prime support of the rational number `E.Δ`, i.e. the primes dividing the numerator or the denominator of `E.Δ`. This is a finite set of primes because each `primeFactors` set is finite and `S` is finite. Here is where finiteness is spent.
3. For a nonzero rational `q` and a prime `p` outside the prime support of `q`, `padicValRat p q = 0`: both `padicValNat p q.num.natAbs` and `padicValNat p q.den` vanish because `p` divides neither.
4. Under an admissible change of variables the discriminant scales by the twelfth power of a unit: `W.Δ = (C.u⁻¹)^12 * E.Δ` with `C.u⁻¹` a nonzero rational.
5. If `E.Δ = 0` then `W.Δ = 0` and `padicValRat p W.Δ = 0`, which is divisible by `12`.
6. Otherwise, `p`-adic valuation is additive on products of nonzero rationals and multiplies by `n` on `n`-th powers (proved here by induction from additivity), so `padicValRat p W.Δ = 12 * padicValRat p (C.u⁻¹) + padicValRat p E.Δ`.
7. For `p` outside `T`, step 3 applied to `E.Δ` kills the last term, leaving `12 * padicValRat p (C.u⁻¹)`, which is divisible by `12`.
8. A multiple of `12` cannot equal `1`, since `12 ∣ 1` would force `12 ≤ 1`.
9. Infinitude of the primes, minus a finite set, gives infinitely many primes outside `T`, so the conclusion has content at almost every prime.

## Why the hypothesis is needed
Steps 3, 4, 6, 8 and 9 are unconditional, but they only convert an isomorphism class into a congruence condition on valuations modulo `12` with a shift depending on that class. Without the hypothesis the shifts range over the discriminants of all high rank curves, an a priori infinite family whose combined prime support need not be finite, and then no single finite `T` exists: for each prime `p` one would have to rule out, for example, a rank `22` curve with `v_p(Δ) = 1`. The wild claim is exactly what collapses the family of shifts to finitely many rationals, whose prime supports can be unioned into one finite set of primes valid for all high rank curves at once. The conclusion is a statement about all primes outside a fixed finite set and all curves, a quantifier order that the hypothesis alone does not display.

```lean
/-- The prime support of a rational number: the primes dividing its numerator or its
denominator. -/
def primeSupport (q : ℚ) : Finset ℕ :=
  q.num.natAbs.primeFactors ∪ q.den.primeFactors

/-- There is a finite set `T` of primes, outside of which the discriminant of every
elliptic curve over `ℚ` of Mordell-Weil rank greater than `21` has `p`-adic valuation
divisible by `12`, and in particular never has `p`-adic valuation equal to `1`.
Infinitely many primes lie outside `T`. -/
def Result : Prop :=
  ∃ T : Finset ℕ,
    ({p : ℕ | p.Prime} \ (T : Set ℕ)).Infinite ∧
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (21 : Cardinal) < mwRank W →
      ∀ p : ℕ, p.Prime → p ∉ T →
        (12 : ℤ) ∣ padicValRat p W.Δ ∧ padicValRat p W.Δ ≠ 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- MATCH. The English prose and the Lean `Result` line up: same fixed finite `T`, same universal quantification over elliptic `W` with `21 < mwRank W`, same two conclusions (`12 ∣ v_p(Δ)` and `v_p(Δ) ≠ 1`), and the "infinitely many primes outside `T`" clause is stated rather than oversold. No extra content claimed. (Minor: "depending on nothing" is just unfolding the existential, harmless.)
- FROM_WILD: NO. The hypothesis is formally load-bearing ,  you cannot get a single universal `T` without collapsing the family ,  but the way it is used is exactly the "trivial / instantiated" case the rubric excludes. The whole derivation is: take `S` from the hypothesis, union the prime supports of the finitely many `E.Δ`, done. Every other ingredient (`Δ` scales by `u^12` under admissible change of variables, `v_p(q)=0` off the prime support, additivity of `v_p`, `12 ∤ 1`, infinitude of primes) is textbook Silverman-level bookkeeping, and the Lean `Result` is a strictly weaker shadow of the hypothesis obtained by applying it to one invariant. Notably the "divisible by 12" is an artifact of allowing non-minimal Weierstrass models: on minimal models the hypothesis gives the much cleaner and obviously-equivalent statement "every curve of rank > 21 has good reduction outside the fixed finite set `T`", which is Shafarevich-finiteness read backwards. Nothing about rank, about 21, or about the Park–Poonen–Voight–Wood heuristic is engaged ,  swap "21" for any constant, or "rank > 21" for any property enjoyed by finitely many curves up to isomorphism, and the identical proof runs. That is decoration, not dependence.
- NOVELTY: KNOWN in the sense that matters. The content is the standard correspondence between "finitely many curves up to isomorphism" and "bad reduction confined to a fixed finite set of primes" ,  Shafarevich's 1962 ICM finiteness theorem is precisely this equivalence (for a finite set `S` of primes, only finitely many iso classes over `Q` have good reduction outside `S`); the `Result` is its converse direction applied to the hypothesis's set. The source paper itself (JEMS 21 (2019) 2859–2903) is where "finitely many of rank > 21" comes from; the derived corollary adds no statement an arithmetic geometer would record. Searches run: "Park Poonen Voight Wood rank 21 finitely many"; "bounded rank elliptic curves good reduction outside finite set of primes discriminant valuation". Neither turned up this exact corollary written down, which is unsurprising ,  it is too immediate to be worth stating, not too novel.
- Verdict: not worth keeping. Formally correct and faithfully rendered, but it is a repackaging of the hypothesis through a known equivalence, with the rank threshold playing no role.

Sources: [arXiv:1602.01431](https://arxiv.org/abs/1602.01431), [ar5iv full text](https://ar5iv.arxiv.org/html/1602.01431), [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf), [Heuristics for the arithmetic of elliptic curves](https://arxiv.org/pdf/1711.10112), [Counting elliptic curves with bad reduction over a prescribed set of primes](https://arxiv.org/pdf/1704.02056)
