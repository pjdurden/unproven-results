# Adding two real-time digit streams without carries never gives an irrational algebraic number

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [091-adding-two-real-time-digit-streams-without-carries-never-giv-try2.lean](091-adding-two-real-time-digit-streams-without-carries-never-giv-try2.lean)

## Result
Fix a base c ≥ 2. Let x = Σ d_n c^{-(n+1)} and y = Σ e_n c^{-(n+1)}, where a multi-stack machine prints each of the digit streams d and e in real time. Suppose the two streams add position by position without carries, so d_n + e_n < c for every n. Then x + y is rational or transcendental.

So an irrational algebraic number such as √2 − 1 can never be split into two numbers whose base-c digits are printed in real time and add digit by digit without carries. The summands x and y can be any such numbers, and the hypothesis is never applied to x or y alone.

## How it follows from the hypothesis
1. **Run the two machines in parallel.** Take a machine M1 for d and a machine M2 for e and build one machine from them:
   - Its stacks are the stacks of M1 and M2 together (`K1 ⊕ K2`, with alphabet `Sum.elim Γ1 Γ2`).
   - Its labels are pairs of labels, and its internal states are pairs of states.
   - The statement for label (q1, q2) runs M1's statement for q1 on the left stacks and the left state. When that statement reaches `goto g`, it goes on with M2's statement for q2 on the right stacks and the right state (`liftL`, `liftR`).
2. **The combined machine follows both runs exactly.**
   - The stacks are merged with `mergeStk`. The lemmas `merge_update_inl` and `merge_update_inr` show that a push or pop on one side leaves the other side unchanged.
   - `liftR_spec` and `liftL_spec` are proved by induction on statements. They show that one combined `stepAux` gives `comb` of the two separate `stepAux` results.
   - `l_ne_none` shows that M1 never halts during its run.
   - Together these give `comb_step`: one step of the combined machine takes `comb (c1 n) (c2 n)` to `comb (c1 (n+1)) (c2 (n+1))`.
   - The start configurations match because both machines start with empty stacks.
3. **Output.** The combined machine outputs (out1 + out2) mod c. There are never any carries, so this equals d_n + e_n. So the stream of digit sums can be computed in real time in base c.
4. **Convergence.** Every digit is at most c − 1, and the geometric series gives Σ (c−1)/c^{n+1} = 1. So both series converge, the series with digits d_n + e_n sums to x + y, and 0 ≤ x + y ≤ 1.
5. **Apply the hypothesis.** If x + y = 1, it is rational. Otherwise Int.fract(x + y) = x + y, so x + y has a base-c expansion that can be computed in real time. The Hypothesis then says x + y is rational or transcendental.

## Why the hypothesis is needed
Let e be the all-zero stream, which a machine with no stacks can print. The Result then says that every number in [0,1] with a real-time base-c expansion is rational or transcendental. Shifting by an integer extends this to all real numbers, which is the open Hartmanis–Stearns conjecture. So the Result is at least as strong as the conjecture, and it cannot be proved without the hypothesis using what is known today.

The new content is the parallel simulation. The conjecture is about one machine. The Result is about how two independent real-time numbers combine: a carry-free sum of two of them is never an irrational algebraic number. This holds even when x and y are both irrational and nothing is known about either one alone.

```lean
/-- The real number whose base-`c` digits are `d`. -/
def baseVal (c : ℕ) (d : ℕ → Fin c) : ℝ :=
  ∑' n, ((d n : ℕ) : ℝ) / (c : ℝ) ^ (n + 1)

/-- If two digit streams are each printed in real time and can be added position by
position without carries, the sum of the two numbers they define is rational or
transcendental. -/
def Result : Prop :=
  ∀ c : ℕ, 2 ≤ c → ∀ d e : ℕ → Fin c,
    RealTimeComputableSeq c d → RealTimeComputableSeq c e →
    (∀ n, (d n : ℕ) + (e n : ℕ) < c) →
    (∃ q : ℚ, baseVal c d + baseVal c e = (q : ℝ)) ∨
      Transcendental ℚ (baseVal c d + baseVal c e)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match.** The English says what `Result` says. Fix c ≥ 2 and two digit streams d, e, each printed in real time by a TM2 machine with d_n + e_n < c for every n. Then baseVal c d + baseVal c e is rational or transcendental. The √2 − 1 remark is a correct restatement of the contrapositive and adds nothing to the claim. Neither side claims more than the other.

- **Why FROM_WILD is NO: the Result is just the Hypothesis.** The write-up shows this itself in "Why the hypothesis is needed." Take e = 0, which a machine with no stacks can print. The Result then becomes Hartmanis–Stearns for numbers in [0,1]. Real-time computability as defined depends only on Int.fract x, so shifting by an integer recovers the full Hypothesis. The two statements are therefore equivalent. Getting the Result from the Hypothesis is a routine closure property: running two real-time machines side by side and adding their outputs digit by digit with no carries is a standard product-machine construction. All the effort went into formalizing that construction (`liftL`/`liftR`, `mergeStk`, `comb_step`), and none of it involves the wild part. Calling this "new content about how two independent real-time numbers combine" overstates it. The carry-free condition removes exactly the case that is hard, so what remains is the conjecture applied to a different real-time stream.

- **What's missing.** The interesting question is whether real-time computable numbers are closed under ordinary addition, with carries. A recent paper lists that as an open problem and notes it would follow from Hartmanis–Stearns. Carries can propagate without bound, so a real-time machine cannot just add digit by digit. The Result requires no carries at all, so it avoids that question completely.

- **Novelty.** I found no source that states this exact carry-free corollary. It is folklore-level: closure of real-time sequences under finite-state, letter-by-letter combination of two streams is standard (Hartmanis–Stearns 1965; Fischer–Meyer–Rosenberg on real-time machines).

- **Searches:** "real-time computable numbers closed under addition Hartmanis Stearns multitape". I took the description of the arXiv paper from the search tool's summary and did not open the PDF.
  - [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
  - [Real Numbers Generated by Cellular Automata (arXiv 2612.06376)](https://arxiv.org/pdf/2612.06376): poses closure of RT_b under addition as open and conditional on HS.
  - [Adamczewski et al., Hartmanis–Stearns problem revisited (arXiv 1601.02771)](https://arxiv.org/pdf/1601.02771)
  - [Hartmanis–Stearns 1965, On the Computational Complexity of Algorithms](https://www.ime.usp.br/~ajb/milestones/On_the_Computational_Complexity_of_Algorithms.pdf)
  - [Fischer–Meyer–Rosenberg, real-time counter machines](https://people.csail.mit.edu/meyer/reat-time-counter-machines.pdf)

**Verdict:** not worth keeping as a result. It is the conjecture restated, with a formalized product-machine lemma attached. The lemma might be worth keeping as library infrastructure.
