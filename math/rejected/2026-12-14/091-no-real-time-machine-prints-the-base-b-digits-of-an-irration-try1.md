# No real-time machine prints the base-b digits of an irrational algebraic number

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [091-no-real-time-machine-prints-the-base-b-digits-of-an-irration-try1.lean](091-no-real-time-machine-prints-the-base-b-digits-of-an-irration-try1.lean)

## Result
Fix a base b ≥ 2. For any real x, take the usual greedy base-b expansion of its fractional part: the n-th digit is ⌊b · fract(bⁿ x)⌋, which equals ⌊b^(n+1) x⌋ mod b. If x is irrational and algebraic (for example √2, the cube root of 2, or the golden ratio), then no multi-stack machine can print this digit sequence in real time, meaning one digit per step and never halting. In particular, no such machine prints the binary digits of √2 at one digit per step.

## How it follows from the hypothesis
1. (`digit_lt`) Since 0 ≤ fract(y) < 1, we have ⌊b · fract y⌋₊ < b. So the greedy digit is a valid element of `Fin b`.
2. (`step`) Write eₖ = fract(bᵏ x) and dₖ = ⌊b·eₖ⌋₊. Then e_{k+1} = b·eₖ − dₖ. The proof uses `Int.fract_eq_iff`. The value b·eₖ − dₖ lies in [0,1), and b^{k+1}x − (b·eₖ − dₖ) equals the integer b⌊bᵏx⌋ + dₖ.
3. (`partial_sum`) By induction using step 2, the partial sums telescope: Σ_{i<N} dᵢ/b^{i+1} = fract x − e_N/b^N.
4. (`greedy_hasSum`) We have 0 ≤ e_N/b^N ≤ (1/b)^N, and (1/b)^N → 0 because b ≥ 2. So the partial sums tend to fract x. The terms are nonnegative, so `hasSum_iff_tendsto_nat_of_nonneg` turns this limit into `HasSum`. So the greedy digits are a base-b expansion of fract x.
5. (`main`) Suppose some machine printed these digits in real time. By step 4, x would satisfy `RealTimeComputableReal b x`. The hypothesis then says x is rational or transcendental. Rational contradicts irrationality, and transcendental contradicts algebraicity.

## Why the hypothesis is needed
Steps 1 to 4 are unconditional, but they only show that the greedy digits really are an expansion of x. The step that rules out every possible stack machine comes only from the conjecture. Nobody knows how to rule out a real-time multi-stack machine for the digits of √2, or of any other irrational algebraic number. Proving this Result outright for even one such x would settle a well-known open problem in complexity theory.

```lean
lemma digit_lt (b : ℕ) (hb : 0 < b) (y : ℝ) : ⌊(b : ℝ) * Int.fract y⌋₊ < b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h0 : 0 ≤ (b : ℝ) * Int.fract y := mul_nonneg hb'.le (Int.fract_nonneg y)
  rw [Nat.floor_lt h0]
  exact mul_lt_of_lt_one_right hb' (Int.fract_lt_one y)

/-- The greedy base-`b` digits of `x`: the `n`-th digit is `⌊b * fract (b^n * x)⌋`,
i.e. `⌊b^(n+1) x⌋ mod b`. -/
def greedyDigit (b : ℕ) (hb : 0 < b) (x : ℝ) (n : ℕ) : Fin b :=
  ⟨⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * x)⌋₊, digit_lt b hb _⟩

def Result : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (x : ℝ), Irrational x → IsAlgebraic ℚ x →
    ¬ RealTimeComputableSeq b (greedyDigit b (by omega) x)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English says: for b ≥ 2 and x irrational and algebraic, no real-time multi-stack machine prints the greedy base-b digits ⌊b·fract(bⁿx)⌋. That is exactly what `Result` states, and it claims nothing more. Two small points, neither of which breaks the match:
- "One digit per step" is modelled as reading the n-th digit from the internal state after step n+1. One `TM2.Stmt` step can do a bounded but non-unit amount of stack work, which is still standard real time.
- "Never halts" is enforced because `step` must return `some`.

**FROM_WILD: NO.** The Result is the hypothesis restated, not a consequence of it.
- **Same statement, contrapositive.** The hypothesis says that anything real-time computable in base b is rational or transcendental. Its contrapositive is that an irrational algebraic x is not real-time computable in base b. The Result is that statement narrowed to one particular digit sequence, the greedy one.
- **The narrowing changes nothing.** An irrational number has exactly one base-b expansion, and the greedy digits are it. So "the greedy digits are not real-time computable" and "x is not real-time computable" say the same thing.
- **The proof adds only routine work.** Steps 1–4 just check that greedy digits sum to fract x, which is standard. Step 5 then applies the hypothesis directly. The "why the hypothesis is needed" section concedes this: proving the Result unconditionally would settle the conjecture. In other words, the Result is the conjecture, specialised in a way that loses nothing.
- **Nothing new comes out of the wild assumption.** The Result does not use the wild assumption to get anything new; it repeats it. Compare the "If true" consequence listed with the hypothesis (no O(n) integer multiplication), which would actually be a derived result.

**Model check.** Real-time k-stack machines can simulate real-time multitape Turing machines step for step, because each tape becomes two stacks. So the Lean model is faithful to the original Hartmanis–Stearns setting, and the statement is the original conjecture, not a weaker variant.

**NOVELTY.** This is the Hartmanis–Stearns conjecture itself, in its usual form "√2 and the like are not real-time computable".
- Adamczewski–Cassaigne–Le Gonidec (arXiv:1601.02771) prove only the one-stack case: no deterministic pushdown automaton generates the expansion. Their "satisfactory solution for multistack machines" refers to machines that are not real-time. Two stacks without a real-time bound can generate any computable number, so their remark does not touch the real-time question here.
- The real-time multi-stack and multitape case is still open, so the Result is not proved unconditionally.

Searched: "Hartmanis-Stearns conjecture real-time computable irrational algebraic number multi-stack".

Sources:
- [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
- [arXiv:1601.02771 (Adamczewski, Cassaigne, Le Gonidec)](https://arxiv.org/abs/1601.02771)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1601.02771)
- [AMS Transactions publication](https://www.ams.org/journals/tran/2020-373-05/S0002-9947-2020-07915-X/home.html)
