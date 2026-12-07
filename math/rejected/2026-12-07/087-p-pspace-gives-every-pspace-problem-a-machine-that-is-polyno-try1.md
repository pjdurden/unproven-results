# P = PSPACE gives every PSPACE problem a machine that is polynomial in both time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [087-p-pspace-gives-every-pspace-problem-a-machine-that-is-polyno-try1.lean](087-p-pspace-gives-every-pspace-problem-a-machine-that-is-polyno-try1.lean)

## Result
Assume P = PSPACE. Then every decision problem in PSPACE is decided by one finite TM2 machine M together with one polynomial p, where p bounds two things at once:
- on each input a, M halts with the correct output bit within p(|a|) steps;
- every configuration that M reaches on input a uses at most p(|a|) stack cells.

So PSPACE would fall inside the class of problems that a single machine solves in polynomial time and polynomial space at the same time. Without the hypothesis this is open, because the `reverse` theorem shows it implies P = PSPACE.

## How it follows from the hypothesis
1. Let f be in PSPACE. The hypothesis gives a TM2 machine T and a polynomial `time` such that T outputs `[f a]` within `time(|a|)` steps.
2. `pushBound` counts the push instructions in a statement. Each step only runs `stepAux` on the statement for the current label, so one step adds at most `stepBound T` cells, the sum of `pushBound` over all labels (`size_update`, `stepAux_size`, `step_size`).
3. The initial configuration holds exactly |a| cells (`initList_size`). By induction on n, any configuration reached after n steps holds at most |a| + n·stepBound cells (`iter_size`).
4. The halting configuration has no label, so stepping it gives `none`, and every later iterate is also `none` (`iter_none`). So any configuration that is actually reached appears at some step n no later than the halting step, and n ≤ time(|a|) (`iter_le`).
5. The polynomial p = X + (stepBound + 1)·time is at least `time`, so it bounds the running time. It is also at least |a| + time·stepBound, so it bounds the space of every reachable configuration.

## Why the hypothesis is needed
The `reverse` theorem shows that Result implies Hypothesis, because a machine that is polynomial in both time and space is in particular a polynomial-time machine. For these machine definitions, Result is therefore equivalent to P = PSPACE, and proving it without the hypothesis would settle that open problem. Steps 2 to 5 hold without the hypothesis, but they only show that polynomial-time machines also use polynomial space. Turning a polynomial-space machine into a polynomial-time one is the part that needs the hypothesis.

```lean
/-- `f` is decided by one TM2 machine that runs in polynomial time and whose every
reachable configuration uses polynomially many stack cells, with one polynomial for both. -/
def InPolyTimeSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (p.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPolyTimeSpace f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says what Result says. Each PSPACE problem gets one TM2 machine and one polynomial that bounds both how long it runs before halting with the right bit and how many stack cells any reachable configuration uses. Lean's definition matches this. The English also admits that Result implies Hypothesis (the `reverse` theorem), so it doesn't overclaim.

FROM_WILD is NO because the proof uses the hypothesis only once, as a black box. It turns InPSPACE f into InP f, and everything after that is the textbook fact DTIME(t) ⊆ DSPACE(t). A machine that runs for t steps adds at most a constant number of cells per step, so it uses at most |a| + c·t cells. The English write-up says this itself: steps 2–5 "hold without the hypothesis." So Result is Hypothesis plus a known modelling lemma. Because `reverse` shows Result ⇔ Hypothesis, it is really a restatement of P = PSPACE dressed up as "PSPACE ⊆ simultaneous poly time/space." Nothing new is learned from the wild assumption. The Lean work (the push-count bound per step and the iterates staying `none` after halting) is a fair piece of formalization engineering, but it isn't a mathematical consequence of P = PSPACE.

NOVELTY is KNOWN because the content is textbook. A machine running in time t touches at most O(t) cells, which gives P ⊆ PSPACE. For a P machine the time and space bounds come from the same polynomial, so given P = PSPACE the simultaneous class is immediate. The search turned up this argument stated as standard (an "easy observation") in several course notes.

Verdict: not worth keeping. It is a restatement of the hypothesis composed with a known lemma.

Sources:
- [Regan, CSE491/596 inclusions](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf)
- [Regan, Lecture on Time and Space Complexity Classes](https://cse.buffalo.edu/~regan/cse491596/CSE491596lect110920.pdf)
- [Goldberg, Oxford CC slides 3](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/slides3.pdf)
- [Liverpool COMP309 Lec 9](https://cgi.csc.liv.ac.uk/~michele/TEACHING/COMP309/2005/Lec9.2.4.pdf)
- [IISc complexity lecture 10](https://www.csa.iisc.ac.in/~chandan/courses/complexity21/lectures/lec10.pdf)
- [Wikipedia: PSPACE](https://en.wikipedia.org/wiki/PSPACE)
