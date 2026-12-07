# Hartmanis–Stearns implies that Σ b^(-2^k) is transcendental in every integer base b ≥ 2

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [091-hartmanis-stearns-implies-that-b-2-k-is-transcendental-in-ev-try2.lean](091-hartmanis-stearns-implies-that-b-2-k-is-transcendental-in-ev-try2.lean)

## Result
For every integer b ≥ 2, the real number Σ_{k≥0} b^(-2^k) is transcendental. In base b its digits are 1 at the positions n where n+1 is a power of 2 and 0 everywhere else.

## How it follows from the hypothesis
1. **The machine.** The machine `kM` has two stacks, a one-letter stack alphabet, labels in `Bool` (which stack is being drained) and a `Bool` state. At each step it pops one cell from the active stack. If the pop succeeds it pushes two cells onto the other stack. If the pop fails (this only happens at the very first step) it pushes one cell. It then peeks at the active stack. If that stack is now empty, the machine outputs digit 1 and switches stacks; otherwise it outputs 0. The lemma `stepAux_kM` computes one step exactly.
2. **The invariant.** Lemma `kInv` says: after step j+1 the active stack has a ≥ 1 cells, the two stacks together hold j+1 cells, and j+1+a is a power of two. The proof is induction using `stepAux_kM`.
3. **Which digits are 1.** Lemma `var_iff` says the digit printed at step n is 1 exactly when n+1 is a power of 2. The invariant puts n+1 strictly between two consecutive powers of 2 whenever the active stack has two or more cells. Lemmas `step_cf` and `dig_rt` then show the machine never halts, prints one digit per step, and so meets `RealTimeComputableSeq`.
4. **Summing the digits.** Lemma `dig_hasSum` reindexes along the injective map k ↦ 2^k − 1. This shows the digits sum to y = Σ b^(-2^k). Comparing with Σ 2^(-(k+1)) = 1 gives 0 ≤ y < 1, so fract y = y and y is real-time computable.
5. **y is irrational.** This is lemma `kemp_irrational`. Suppose y = p/q. Let N = 2^K with K = 2q. Then b^N times the first K+1 terms is an integer m, so q·b^N·(tail) is an integer. The tail is positive and at most 2/b^(2N), so this integer lies strictly between 0 and 2q/b^N < 1. That is impossible.
6. **Conclusion.** The hypothesis says y is rational or transcendental, and step 5 rules out rational.

## Why the hypothesis is needed
Mathlib proves only steps 1 to 5: building and checking the machine, and irrationality. Getting from irrational to transcendental needs a transcendence theorem for lacunary series. The unconditional proof uses Mahler's functional-equation method, which is not in Mathlib. Here the hypothesis supplies that step, because the digits of this number can be printed in real time.

```lean
/-- For every integer base `b ≥ 2`, the number `∑_{k ≥ 0} b^(-2^k)` is transcendental. -/
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → Transcendental ℚ (∑' k : ℕ, 1 / (b : ℝ) ^ (2 ^ k))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The Result is unconditionally known, and the hypothesis only fills a gap in Mathlib, not a gap in mathematics.

- **Match:** The Result says Σ_{k≥0} b^(-2^k) is transcendental for every integer b ≥ 2. The English claim says exactly that. The extra remark about which base-b digits are 1 is a correct description of the number. It is not an added claim.
- **From the wild part:** The truth of the Result does not depend on Hartmanis–Stearns. It is a special case of known theorems:
  - Kempner (1916) proved that Σ 2^(-2^n) is transcendental.
  - Mahler (1929) proved that Σ α^(d^n) is transcendental for every algebraic α with 0 < |α| < 1 and every d ≥ 2. Taking α = 1/b and d = 2 gives the Result.
  - Knight gave an elementary proof, which Adamczewski's survey reproduces.

  The hypothesis is applied once, to a single, specific number whose digits are easy to generate in real time. It stands in for "Mahler's method is not in Mathlib", which is a formalisation gap, not a mathematical one. The submission says so itself. The real-time machine and the irrationality argument are routine. The Hartmanis–Stearns literature already lists the Kempner number and its relatives as standard examples of real-time computable transcendental numbers, which is consistent with the conjecture rather than evidence for it.
- **Novelty:** The search "Kempner 1916 transcendence sum b^{-2^k} Mahler lacunary series" found:
  - [Adamczewski, "The many faces of the Kempner number" (arXiv 1303.1685)](https://arxiv.org/pdf/1303.1685)
  - [Kempner, "On transcendental numbers", Trans. AMS 17 (1916)](https://www.ams.org/journals/tran/1916-017-04/S0002-9947-1916-1501054-4)
  - [Wikipedia: Kempner number](https://en.wikipedia.org/wiki/Kempner_number)
  - [Tanaka, RIMS Kôkyûroku 1219 (on Mahler's 1929 lacunary-series result)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1219-12.pdf)

**Verdict:** Not worth keeping. It is a known 1916/1929 theorem with the conjecture used only as a placeholder for a missing library proof.
