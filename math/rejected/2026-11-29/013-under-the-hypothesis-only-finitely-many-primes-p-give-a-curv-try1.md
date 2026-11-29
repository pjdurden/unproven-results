# Under the hypothesis, only finitely many primes p give a curve y² = x³ − p²x of rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [013-under-the-hypothesis-only-finitely-many-primes-p-give-a-curv-try1.lean](013-under-the-hypothesis-only-finitely-many-primes-p-give-a-curv-try1.lean)

## Result
Let E_p be the curve y² = x³ − p²x. For a prime p this is the congruent number curve attached to p. Under the hypothesis, the set of primes p for which the Mordell–Weil group of E_p over ℚ has rank greater than 21 is finite. So the ranks of the congruent number curves of all but finitely many primes are at most 21.

## How it follows from the hypothesis
1. For n ≠ 0 the curve E_n has discriminant 64 n⁶, which is nonzero. So E_n is an elliptic curve and the hypothesis applies to it.
2. Suppose E_p = C • E_q for an admissible change of variables C = (u, r, s, t). Compare the coefficients a₁, a₂ and a₄ of both sides:
   - a₁ gives u⁻¹·2s = 0, so s = 0.
   - a₂ gives u⁻²·3r = 0, so r = 0.
   - a₄ then gives p² = u⁻⁴q².
   For positive p and q this means p = v²q with v = u⁻¹ ∈ ℚ.
3. If p and q are primes with p = v²q for some rational v, then pq = (vq)² is a rational square. A natural number that is a rational square is the square of a natural number, say pq = k². Then p divides k, so q = p·j² and p divides q, which forces p = q.
4. The hypothesis gives a finite set S. For each prime p of rank above 21, pick E ∈ S and C with E_p = C • E. If two primes p and q pick the same E, then E_p = (C·D⁻¹) • E_q, and steps 2 and 3 give p = q. So this choice is an injective map from those primes into the finite set S, and the set of such primes is finite.

## Why the hypothesis is needed
The proof only uses the fact that different primes give non-isomorphic curves; on its own that says nothing about ranks. To get the result without the hypothesis you would need to control the Mordell–Weil ranks of the whole family E_p. No such bound is known: it is open whether these ranks are bounded at all. Mathlib also has nothing about Mordell–Weil groups beyond the group law. The hypothesis is the only input that limits rank above 21 to finitely many classes; the argument above passes that finiteness on to the primes.

```lean
/-- The curve `y² = x³ - n² x`; for a prime `n` it is the congruent number curve of `n`. -/
def congruentCurve (n : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -n ^ 2, a₆ := 0 }

/-- Only finitely many primes `p` have a congruent number curve `y² = x³ - p² x`
of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (congruentCurve (p : ℚ))}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result says the set of primes p where `mwRank (congruentCurve p) > 21` is finite. The English says the same thing and claims nothing more. "Congruent number curve" correctly describes y² = x³ − p²x.
- **FROM_WILD: NO, for two reasons.**
  1. **The hypothesis is only used as a special case.** The proof restricts the hypothesis to one family of curves and adds one easy fact: different primes give non-isomorphic curves E_p (this follows from p = v²q ⇒ p = q). That adds nothing about ranks. Saying finitely many curves in this family have rank > 21 is just the hypothesis applied to that family.
  2. **Result is already known to be true without the hypothesis.** The "Why the hypothesis is needed" section is wrong. A classical 2-descent (2-isogeny descent on E_p and its isogenous curve) bounds the rank of E_p for every prime p:
     - p = 2: rank 0
     - p ≡ 3 (mod 8): rank 0
     - p ≡ 5 or 7 (mod 8): rank ≤ 1
     - p ≡ 1 (mod 8): rank ≤ 2

     So no prime curve has rank anywhere near 21. The set in Result is empty, and Result follows from textbook mathematics (Koblitz-style exercises, the classical theory of congruent primes). It does not depend on whether ranks are uniformly bounded. The claim that "it is open whether these ranks are bounded at all" is false for prime p. It would only be true for n with many prime factors, and even then the bound grows with the number of prime factors of n.
- **Verdict:** Drop it. It is a special case of the hypothesis, and its conclusion is already known to be true unconditionally (in fact the set is empty).
- **Search:** "rank of congruent number curve y^2=x^3-p^2x prime p at most 2 descent". The sources confirm that 2-descent on E_p and its 2-isogenous curves gives the classical rank bounds for prime p. The search didn't return a source that states the p = 2 case explicitly; rank 0 there is the classical result that 2 is not a congruent number.
  - [SFU thesis, On Recognizing Congruent Primes](https://summit.sfu.ca/_flysystem/fedora/sfu_migrate/6418/etd2599.pdf)
  - [arXiv 2006.08113, Constructing congruent number elliptic curves using 2-descent](https://www.arxiv.org/abs/2006.08113)
  - [arXiv 0706.4344, 2-Selmer groups and BSD for the congruent number curve](https://arxiv.org/pdf/0706.4344)
  - [arXiv 1110.5959, On congruent primes and class numbers of imaginary quadratic fields](https://arxiv.org/pdf/1110.5959)
  - [Park–Poonen–Voight–Wood, arXiv 1602.01431](https://arxiv.org/abs/1602.01431) (source of the hypothesis)
