# Hartmanis-Stearns implies a real-time machine gets infinitely many digits of any irrational algebraic number wrong

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [091-hartmanis-stearns-implies-a-real-time-machine-gets-infinitel-try2.lean](091-hartmanis-stearns-implies-a-real-time-machine-gets-infinitel-try2.lean)

## Result
Fix a base b ≥ 2 and an irrational algebraic number α. Take any digit sequence that a real-time multi-stack machine can print, and any base-b expansion of the fractional part of α. The two sequences differ at infinitely many positions. So a real-time machine cannot print the digits of √2, or of any other irrational algebraic number, even if it is allowed finitely many mistakes.

The converse also holds. The result implies the Hartmanis-Stearns statement back again, so the two are equivalent.

## How it follows from the hypothesis
1. **Lifting statements.** Any TM2 statement over the internal state σ can be lifted to a statement over σ × A. The lifted statement acts on the first component and leaves the extra component alone (`liftStmt`). By induction on the statement, running the lifted statement from (v, a) gives the original run with a attached to the final state (`stepAux_lift`).
2. **Adding a finite-state component.** Start each step with an extra `load` that updates the A-part, using a function of the current state (`augM`). Then one step of the new machine copies one step of the old machine and moves the extra component forward once (`step_aug`).
3. **A saturating counter.** Take A = Fin (N+2) as a counter that stops at N+1 (`ctr`, `ctrUpd`, `ctr_succ`). Change the output map so it prints a fixed table of digits while the counter is at most N, and the original digit after that. The result is a real-time machine for the sequence "e on positions below N, d after that" (`rt_patch`). So real-time computability survives any change to finitely many digits.
4. **Main argument.** Suppose d agreed with an expansion e of fract α at every position from N on. Patching d's first N digits to match e turns d into exactly e. Then e is real-time computable, so α is real-time computable in base b. The hypothesis then says α is rational or transcendental. Either answer contradicts α being irrational and algebraic.
5. **Converse.** Apply the result with d = e and N = 0. It shows that no real-time computable real is both irrational and algebraic, which is the Hartmanis-Stearns statement.

## Why the hypothesis is needed
Nobody currently knows how to show that a single irrational algebraic number, such as √2, has base-b digits that no real-time machine can print exactly. The Result is stronger than that, because it also rules out printing the digits with finitely many errors. Step 5 shows the Result implies the full conjecture, so proving the Result without the hypothesis would settle an open problem. The hypothesis is the only source of the impossibility. The rest of the proof is a general construction showing that real-time machines can absorb any finite set of corrections.

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α →
    ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ e : ℕ → Fin b,
      HasSum (fun n => ((e n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract α) →
    ∀ N : ℕ, ∃ n, N ≤ n ∧ d n ≠ e n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches the Lean Result. "Differ at infinitely many positions" is exactly `∀ N, ∃ n ≥ N, d n ≠ e n`, and the Result covers every expansion `e` of fract α and every real-time sequence `d`. One caveat: the English also claims the converse, that the two statements are equivalent, and the Lean Result does not formalize that. The converse is trivial and true, though (take d = e and N = 0, then use the classical split), so it does not overclaim anything substantive.
- **From the wild part.** The answer is NO because the Result is a restatement of the hypothesis. The write-up proves the two are equivalent in step 5. All the extra content is the fact that real-time computability survives changing finitely many digits. Hartmanis–Stearns and Fischer–Meyer–Rosenberg treat that as folklore: you add a finite counter to the machine's state, which is steps 1–3 of the write-up. "With finitely many errors" sounds stronger than the conjecture, but it is not really stronger, because the corrections are free. The hypothesis is the only source of impossibility, and the Result only re-packages it, so it brings nothing new.
- **Novelty.** One search: "Hartmanis-Stearns conjecture real-time computable finitely many digits changed closure". It found no paper stating this exact equivalence. Even so, the finite-patch closure argument is the standard kind found in the classic real-time sequence-generation papers (Fischer–Meyer–Rosenberg). Any specialist would see the result as an immediate corollary or reformulation, not a new result.
- **Verdict:** not worth keeping.

Sources:
- [Hartmanis–Stearns conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
- [Fischer–Meyer–Rosenberg, Time-Restricted Sequence Generation](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf)
- [Real-time counter machines](https://people.csail.mit.edu/meyer/reat-time-counter-machines.pdf)
- [Real-Time Computability of Real Numbers by CRNs (arXiv 1803.10267)](https://arxiv.org/abs/1803.10267v1)
- [Lipton, "A conjecture of Hartmanis"](https://rjlipton.com/2009/02/24/a-conjecture-of-hartmanis/)
