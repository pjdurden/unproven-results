# Finite rings with 2 invertible and all units of 2-power order satisfy x^65537 = x

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [016-finite-rings-with-2-invertible-and-all-units-of-2-power-orde-try1.lean](016-finite-rings-with-2-invertible-and-all-units-of-2-power-orde-try1.lean)

## Result
Let R be a finite ring with 1, not assumed commutative, in which 2 is invertible. If every unit of R has order a power of 2, then x^65537 = x for every element x of R, including the non-units.

The exponent is the same for all such rings, whatever their size. The converse (Result implies Hypothesis) is also proved. This revision fixes the one reported error, the final arithmetic step of `hcard` in `rev`, and writes out one implicit argument in `reverse`. I had no Lean compiler in this session, so these edits have not been compiled.

## How it follows from the hypothesis
1. `cover`, `ring_case`, `main`: each x lies in the image of Z[X]/ker, a finite commutative ring A embedded in R. A inherits both assumptions: units of A map to units of R, and 2 has 2-power order.
2. `comm_case`: if y^2 = 0 in A, then 1+y is a unit and (1+y)^(2^k) = 1 + 2^k y = 1. Since 2 is invertible, y = 0, so A is reduced.
3. `pow_idem`, `local_case`: some positive power e of any a in A is idempotent, and ae + (1-e) is a unit. If a is nonzero in a residue field, this unit has the same image as a. So every nonzero element of every residue field K has 2-power order.
4. `field_case`: the unit group of K is cyclic, so |K| = p^n = 2^m + 1 with p odd.
5. `arith`, `fermat_exp`: if n is even, factoring p^n - 1 forces p^n = 9. If n is odd and greater than 1, p^n - 1 has an odd factor greater than 1, which is impossible. If n = 1, then p is a Fermat prime 2^(2^j) + 1, and the hypothesis forces j ≤ 4. In every case 2^m divides 65536.
6. `comm_case`: hence x^65537 - x lies in every maximal ideal of A. An idempotent power e of it has 1-e a unit, so e = 0. The element is nilpotent, hence zero because A is reduced.

## Why the hypothesis is needed
If p = 2^(2^n) + 1 were prime with n > 4, then Z/p would satisfy the assumptions. A generator of its unit group would have order 2^(2^n) > 65536, so the identity would fail. This is `reverse`, so proving Result outright would settle the hypothesis.

```lean
/-- In a finite ring where 2 is invertible and every unit has 2-power order,
every element satisfies `x ^ 65537 = x`. -/
def Result : Prop :=
  ∀ (R : Type) [Ring R] [Finite R], IsUnit (2 : R) →
    (∀ u : Rˣ, ∃ k : ℕ, u ^ (2 ^ k) = 1) → ∀ x : R, x ^ 65537 = x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English theorem agrees with `Result`: finite unital ring, not assumed commutative, 2 invertible, every unit of 2-power order, and the identity for all elements including non-units. The zero ring and `R : Type` cause no mismatch. The remark that the converse is proved goes beyond `Result`. It is attributed to a separate lemma (`reverse`), so I did not count it as an overclaim. It is mathematically correct, but the author says the latest edits were not compiled, so check that `reverse` was covered by the Lean run.

**FROM_WILD.** The hypothesis is used at full strength and cannot be dropped. Result implies Hypothesis by taking R = Z/p, so Result does not follow from known mathematics. I still answer NO because it is in substance a restatement.
- The unconditional part is standard:
  - A finite ring with 2 invertible and all units of 2-power order is reduced, so it is a finite product of finite fields, and is automatically commutative. The non-commutative generality therefore adds nothing.
  - Each field has q − 1 a power of 2, so q = 9 or q is a Fermat prime.
- This gives an unconditional equivalence: x^65537 = x holds on all such rings if and only if q − 1 divides 65536 for every such field. Since 9 − 1 = 8 always divides 65536, this says exactly that no Fermat prime exceeds 65537.
- The hypothesis enters in one line, as the bound j ≤ 4 at the end of `arith`/`fermat_exp`. The number 65537 in the conclusion is F4 copied from the hypothesis.
- No mechanism specific to Fermat numbers is used. Any assumed largest Fermat prime P would give x^P = x by the same argument.
- The equivalence claimed in the submission supports this: it repackages "F4 is the last Fermat prime" through a known classification.
- It is a borderline call, since the ring statement ranges over a formally wider class. Under the "if unsure, answer NO" rule it is still NO.

**NOVELTY.** I ran three web searches, on finite rings with 2-group units and Fermat primes/F_9, on "x^65537 = x" with 2-power-order units, and on rings with u^(2^n) = 1 and potent rings. I worked from search summaries and did not read the papers in full. None showed the exact conditional identity x^65537 = x, but the underlying classification is published:
- "Fuchs' problem for p-groups", https://arxiv.org/abs/1901.10081. A finite 2-group is the unit group of a ring of odd characteristic exactly when it has the form C_8^t × ∏ C_{2^{n_i}}^{s_i}, with each 2^{n_i} + 1 a Fermat prime. The C_8 factor comes from F_9. Adding the hypothesis to this result immediately makes the unit-group exponent divide 2^16.
- "Fuchs' problem for indecomposable abelian groups", https://arxiv.org/abs/1505.03508. For a prime q, q^m − 1 is a power of 2 exactly when q is a Fermat prime with m = 1, or q = 3 with m = 2. This is the content of `arith`.
- Related work on 2-UU and 2-UQ type rings, with no Fermat-prime identity showing in the results: https://arxiv.org/abs/2509.11319 and https://arxiv.org/abs/2508.06689.

NOT FOUND applies only to the literal statement. Mathematically it is an immediate corollary of the known classification plus the hypothesis. Verdict: not worth keeping.
