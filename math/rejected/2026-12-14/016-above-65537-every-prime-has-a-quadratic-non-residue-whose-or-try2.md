# Above 65537, every prime has a quadratic non-residue whose order is at most a third of the maximum

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [016-above-65537-every-prime-has-a-quadratic-non-residue-whose-or-try2.lean](016-above-65537-every-prime-has-a-quadratic-non-residue-whose-or-try2.lean)

## Result

For every prime p > 65537, some quadratic non-residue a mod p has multiplicative order at most (p − 1)/3. In particular, a quadratic non-residue does not have to be a primitive root modulo p.

For a Fermat prime p = 2^(2^n) + 1 the opposite holds. There every quadratic non-residue is a primitive root, so every non-residue has the largest possible order, p − 1. If the hypothesis is true, this behaviour stops completely after 65537.

## How it follows from the hypothesis

1. Write p − 1 = 2^k · m with m odd. This is the lemma `two_pow_mul_odd_decomp`, proved by strong induction.
2. Show m ≠ 1. If m = 1 then p = 2^k + 1 with k ≠ 0. By `Nat.pow_of_pow_add_prime`, k = 2^j. If j ≤ 4 then p ≤ 65537, which is false, so 4 < j. Now p = 2^(2^j) + 1 is prime, and the Hypothesis says it is not. Since m is odd and m ≠ 1, we get m ≥ 3.
3. A finite field of odd characteristic has a non-square, so pick a non-square c in ZMod p. Then c ≠ 0. Euler's criterion gives c^(p/2) ≠ 1, and since c^(p/2) is ±1, c^(p/2) = −1.
4. Set a = c^m. Then a^(p/2) = (c^(p/2))^m = (−1)^m = −1 ≠ 1, because m is odd. By Euler's criterion, a is a non-square.
5. a^(2^k) = c^(m·2^k) = c^(p−1) = 1 by Fermat's little theorem. So the order of a divides 2^k, and therefore it is at most 2^k.
6. 3 · ord(a) ≤ m · 2^k = p − 1.

## Why the hypothesis is needed

The Result fails at every Fermat prime above 65537. Suppose p = 2^(2^n) + 1 is prime. Then p − 1 is a power of two, and every non-square a satisfies a^((p−1)/2) = −1. So the order of a is exactly p − 1, and no non-square has a smaller order. This means any proof of the Result must rule out Fermat primes beyond F4, which is the open problem itself. The only extra input is that the odd part m of p − 1 is greater than 1, and that comes from the Hypothesis through step 2.

```lean
/-- For every prime `p > 65537` some quadratic non-residue mod `p` has
multiplicative order at most `(p - 1) / 3`. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → 65537 < p →
    ∃ a : ZMod p, ¬ IsSquare a ∧ 3 * orderOf a ≤ p - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as the Lean Result: for every prime p > 65537 there is a quadratic non-residue whose order is at most (p−1)/3. The "in particular" sentence and the Fermat-prime commentary go no further than that.
- **From the wild part: no, because the Result is the Hypothesis restated.** For a prime p, these are equivalent:
  - some non-residue has order at most (p−1)/3;
  - some non-residue is not a primitive root;
  - the odd part of p−1 is greater than 1;
  - p is not of the form 2^k+1.
  
  A prime of the form 2^k+1 must have k = 2^j. So "every prime above 65537 has such a non-residue" is exactly "no Fermat prime above F4". The writeup admits this ("any proof of the Result must rule out Fermat primes beyond F4"). The proof does no real work beyond this equivalence. It turns the Hypothesis into "m ≠ 1" using the standard 2^k+1 lemma, then runs textbook Euler's criterion arguments. This is a disguised reformulation of the open problem, which is a restatement, so the answer is NO.
- **Novelty: known.** Křížek and Somer (Mathematica Bohemica 126(3), 2001) prove that an odd n ≥ 3 is a Fermat prime if and only if the primitive roots mod n are exactly the quadratic non-residues mod n. Swapping the quantifier in that theorem gives the Result directly from the Hypothesis. The forward direction is also written up on number.subwiki.
- **Verdict:** not worth keeping. It is the conjecture again under a known equivalence.

Sources:
- [Křížek and Somer, Mathematica Bohemica 126.3 (2001), paper](https://emis.univie.ac.at/journals/MB/126.3/mb126_3_1.pdf)
- [Křížek and Somer, Mathematica Bohemica 126.3 (2001), abstract page](https://www.maths.tcd.ie/EMIS/journals/MB/126.3/1.html)
- [number.subwiki: Fermat prime implies every quadratic nonresidue is a primitive root](https://number.subwiki.org/wiki/Fermat_prime_implies_every_quadratic_nonresidue_is_a_primitive_root)
- [number.subwiki: Quadratic nonresidue equals primitive root for Fermat prime](https://number.subwiki.org/wiki/Quadratic_nonresidue_equals_primitive_root_for_Fermat_prime)
- [arXiv 1710.04320, Quadratic residues that are not primitive roots](https://arxiv.org/pdf/1710.04320)
