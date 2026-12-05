# Assuming F4 is the last Fermat prime, every prime above 65537 has a quadratic non-residue that is not a primitive root

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [016-assuming-f4-is-the-last-fermat-prime-every-prime-above-65537-try2.lean](016-assuming-f4-is-the-last-fermat-prime-every-prime-above-65537-try2.lean)

## Result
Let p be a prime with p > 65537. Then some nonzero residue a mod p is a quadratic non-residue and is also not a primitive root. In other words, for every such prime the set of primitive roots mod p is strictly smaller than the set of quadratic non-residues.

Primitive roots are always non-residues. For an odd prime p, the two sets are equal exactly when p − 1 is a power of 2, that is, when p is a Fermat prime. The hypothesis is therefore what makes the two sets differ for every large prime.

## How it follows from the hypothesis
1. (`odd_part`) Write p − 1 = 2^k · m with m odd. Suppose m = 1. Then p = 2^k + 1 is prime and k ≠ 0, so Mathlib's `pow_of_pow_add_prime` gives k = 2^n. If n ≤ 4, then p ≤ 2^16 + 1 = 65537, which is impossible. So n > 4, and the Hypothesis says 2^(2^n) + 1 is not prime, another contradiction. So p − 1 has an odd divisor m > 1.
2. The group (ZMod p)ˣ is cyclic of order p − 1. Pick a generator g, so orderOf g = p − 1. Since p is odd, write p − 1 = 2h with h > 0.
3. Let a = g^m. Suppose a = r·r is a square. Then a^h = r^(2h) = r^(p−1) = 1, so g^(m·h) = 1. That means 2h divides m·h, so 2 divides m, which contradicts m being odd. So a is not a square.
4. Write p − 1 = m·c with c > 0. Then a^c = g^(p−1) = 1. If a had order p − 1, then p − 1 would divide c. But c ≤ p − 1 = m·c with m ≥ 2, so that cannot happen. So a is not a primitive root.

## Why the hypothesis is needed
Without the hypothesis the statement is false for any Fermat prime p = F_n with n > 4. In that case p − 1 = 2^(2^n), and in a cyclic group of 2-power order every non-square generates the whole group, so every non-residue is a primitive root. So Result says exactly that no prime above 65537 has p − 1 equal to a power of 2. That covers every possible Fermat number at once, which is the open content of the hypothesis. Step 1 is the only place the hypothesis is used, and steps 2 to 4 turn that arithmetic fact into the gap between non-residues and primitive roots.

```lean
/-- For every prime `p > 65537` there is a unit mod `p` that is a quadratic
non-residue but not a primitive root. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → 65537 < p →
    ∃ a : (ZMod p)ˣ, ¬ IsSquare a ∧ orderOf a ≠ p - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. Result is the Hypothesis restated through a known textbook equivalence, so nothing new is gained.

- **Match:** The English claim says exactly what Result says: for every prime p > 65537 there is a unit mod p that is a non-square and does not have order p − 1. Nothing more is claimed.
- **Why the hypothesis isn't really doing new work:** It is a known fact that, for an odd prime p, every quadratic non-residue is a primitive root exactly when p is a Fermat prime, meaning p − 1 is a power of 2. Any prime of the form 2^k + 1 is a Fermat number F_n. So Result says "no prime above 65537 is a Fermat prime", which is the Hypothesis itself. The implication runs both ways: if some F_n with n > 4 were prime, Result would fail at p = F_n. The submission admits this in its "Why the hypothesis is needed" section. Steps 2 to 4 are only the standard proof of the known characterisation. This is a restatement, so the answer is NO.
- **Novelty:** The characterisation is standard. Křížek and Somer proved it, and Gun, Ramakrishnan, Sahu and Thangadurai (Mathematica Bohemica, 2005) cite it: primitive roots equal non-residues mod n exactly when n is a Fermat prime or twice one. A 2016 arXiv paper states it, and it appears on number.subwiki and as a textbook exercise. I searched for "every quadratic non-residue is a primitive root if and only if p is a Fermat prime."

Sources:
- [Quadratic residues that are not primitive roots (arXiv 1710.04320)](https://arxiv.org/pdf/1710.04320)
- [The largest cycles consist by the quadratic residues and Fermat primes (arXiv 1601.06509)](https://arxiv.org/pdf/1601.06509)
- [Mathematica Bohemica 130(4) 2005, Gun–Ramakrishnan–Sahu–Thangadurai](https://emis.univie.ac.at/journals/MB/130.4/mb130_4_5.pdf)
- [Quadratic nonresidue equals primitive root for Fermat prime (subwiki)](https://number.subwiki.org/wiki/Quadratic_nonresidue_equals_primitive_root_for_Fermat_prime)
- [Vanderbilt intro number theory exam solutions](https://math.vanderbilt.edu/rolenl/IntroNTExam2S.pdf)
