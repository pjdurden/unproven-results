# Under P = PSPACE, every polynomial-space problem has one decider that is polynomial in both time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [087-under-p-pspace-every-polynomial-space-problem-has-one-decide-try1.lean](087-under-p-pspace-every-polynomial-space-problem-has-one-decide-try1.lean)

## Result
Suppose a decision problem on binary strings is decided by a finite multi-stack Turing machine (Mathlib's `FinTM2`) that halts on every input and uses polynomially many stack cells. Then one `FinTM2` machine and one polynomial `p` satisfy both of the following on every input `a`:

- the machine outputs `[f a]` within `p(|a|)` steps;
- every configuration on its run uses at most `p(|a|)` stack cells.

So a single machine is both fast and space-bounded, and the same polynomial bounds both.

## How it follows from the hypothesis
1. Take `f` in PSPACE. The hypothesis gives a polynomial-time decider `h` with time polynomial `T`. On input `a` it halts after some `s ≤ T(|a|)` steps (`outputsInTime_run`).
2. Let `B` be the largest number of `push` instructions in any single statement of the machine. There are finitely many labels, so `B` exists as a `Finset.sup`. One `stepAux` increases the total stack size by at most the `pushCount` of the statement it runs (`stepAux_size`). This is proved by induction on the statement using `stkSize_update_le`: a `push` adds one cell and a `pop` adds none.
3. By induction on the number of steps, a configuration reached after `n` steps has size at most the initial size plus `n·B` (`run_size`).
4. The initial configuration has size at most `|a|`, because only the input stack is non-empty (`initList_stk_len`, `initList_size`).
5. Once the run reaches the halting configuration, every later iterate is `none` (`iterate_none`, `after_halt`). So any configuration actually reached has `n ≤ s ≤ T(|a|)`.
6. Set `p = T + X + B·T`.
   - Time: `T ≤ p`, so the time bound carries over (`outputsInTime_mono`).
   - Space: size ≤ `|a| + n·B` ≤ `|a| + B·T(|a|)` ≤ `p(|a|)`.

## Why the hypothesis is needed
The Result implies the Hypothesis (`reverse`), because a polynomial time bound is directly a `TM2ComputableInPolyTime` witness. So proving the Result without the hypothesis would prove PSPACE ⊆ P, which is open. The hypothesis supplies the time bound. The space bound then follows from the elementary fact in step 2: running time controls space.

```lean
/-- `f` has a single TM2 decider and a single polynomial `p` bounding both its running time
and the stack space of every configuration on its run. -/
def InPolyTimeAndSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (p.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPolyTimeAndSpace f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The match is fine. The English says "under P = PSPACE" and gives the same conclusion as `Result`: one FinTM2 decider, and one polynomial that bounds both the step count and the stack size of every configuration reached. It doesn't claim anything beyond that.

The result is not worth keeping, because it is a restatement of the hypothesis:
- **It's equivalent to the hypothesis.** The write-up proves `reverse` itself (Result → Hypothesis). So the Result says P = PSPACE again, with a space bound added.
- **The added space bound comes from known facts, not from the hypothesis.** The hypothesis is used once, to turn a PSPACE decider into a P decider. Everything else holds without it. A machine that runs for t steps uses at most |input| + B·t cells (TIME(t) ⊆ SPACE(t)), and that is exactly why P ⊆ PSPACE is known to be true. A P machine therefore already meets both bounds with the one polynomial p = T + X + B·T. In complexity terms the Result just says "P ⊆ the class of problems with one machine that is both poly-time and poly-space", and that class is P.
- **Small oddity.** The Result never uses the original PSPACE machine's space bound. It discards that machine and re-derives a space bound from the time bound.

**Novelty:** TIME(f) ⊆ SPACE(f) is textbook material; the lecture notes below call it "easy". Nothing new beyond the restated hypothesis. The search was "Turing machine running in time t uses at most t space P subset of PSPACE proof".

Sources:
- [Oxford CC slides 3 (Goldberg)](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/slides3.pdf)
- [Oxford CC slides 6, space complexity](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/2018-19/slides6.pdf)
- [Waterloo CS365, Space Complexity](https://cs.uwaterloo.ca/~eblais/cs365/w25/space)
- [UMB CS420 lecture 28](https://cs.umb.edu/~stchang/cs420/s22/lectures/lecture28.pdf)
