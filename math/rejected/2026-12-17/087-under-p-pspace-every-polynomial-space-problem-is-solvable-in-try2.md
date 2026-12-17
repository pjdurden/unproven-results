# Under P = PSPACE, every polynomial-space problem is solvable in polynomial time and polynomial space at once

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [087-under-p-pspace-every-polynomial-space-problem-is-solvable-in-try2.lean](087-under-p-pspace-every-polynomial-space-problem-is-solvable-in-try2.lean)

## Result
Assume P = PSPACE. Take any decision problem that some finite TM2 machine solves in polynomial space. Then a single machine solves it within two bounds set by one polynomial q. On every input a, it halts with the correct answer within q(|a|) steps, and no configuration on its run uses more than q(|a|) stack cells. So PSPACE collapses to TISP(poly, poly), the class of problems solvable with polynomial time and polynomial space at the same time. The converse is also proved, so the two statements are equivalent.

## How it follows from the hypothesis
1. **Step growth lemma.** Count the `push` instructions in a statement tree, taking the larger count of the two arms at each `branch`. Running one statement tree (`stepAux`) raises the total stack length by at most that count. A `pop` never raises it. `peek`, `load`, `goto` and `halt` leave it unchanged. The proof is by induction on the statement. It uses a lemma about how the total stack length changes under `Function.update`.
2. **Uniform bound per step.** For a finite machine, let D be the sum of the push counts over all labels. One step of `TM2.step` then raises `cfgSize` by at most D.
3. **Run growth.** By induction on n, a configuration reached after n steps has size at most (initial size) + n·D. The initial configuration has size |a|, because only the input stack is nonempty.
4. **No configuration after halting.** The halting configuration has no label, so the step after it returns `none`, and so does every later iterate. If the run halts at step s, then any configuration reached after n steps has n ≤ s.
5. **Using the hypothesis.** For f in PSPACE, the hypothesis gives a TM2 machine that halts with output `[f a]` within T(|a|) steps, where T is a polynomial. By steps 3 and 4, every configuration on its run has size at most |a| + T(|a|)·D.
6. Take q = X + T·(D+1). Then q bounds the running time, and by step 5 it also bounds the space of every configuration on the run.
7. (`reverse`) In the other direction, dropping the space bound leaves a polynomial-time machine. So Result implies the Hypothesis.

## Why the hypothesis is needed
Result needs a polynomial bound on the running time of a machine for every PSPACE problem. A machine with only a polynomial space bound may need exponentially many steps. Nothing weaker than PSPACE ⊆ P is known to shorten such runs. The converse, proved as `reverse`, shows that Result implies P = PSPACE outright. So proving Result without the hypothesis would settle the open question.

```lean
/-- `f` is decided by one finite TM2 machine which, for some polynomial `q`, halts with
output `[f a]` within `q(|a|)` steps, and every configuration along its run uses at most
`q(|a|)` stack cells: simultaneous polynomial time and polynomial space. -/
def InPTISP (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (q.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ q.eval a.length

/-- Every polynomial-space decision problem is solvable in simultaneous polynomial time
and polynomial space. -/
def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPTISP f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English section headed "Result" says what `Result` says: under P = PSPACE, every PSPACE problem is decided by one TM2 machine that halts within q(|a|) steps and uses at most q(|a|) stack cells in every configuration on its run. The English also mentions the converse, which is a separate theorem (`reverse`), not part of `Result`. That is a side remark and doesn't make the claim stronger, so I count it as a match.

**From the wild part: no.** `Result` is a restatement of the hypothesis. All the proof adds is the standard fact that time bounds space, DTIME(t) ⊆ DSPACE(t): a machine running in T steps adds at most a constant D cells per step, so it uses at most |a| + T·D space. P ⊆ PSPACE is known, and in fact P = TISP(poly, poly), so "PSPACE ⊆ TISP(poly, poly)" is just "PSPACE ⊆ P" written another way. The write-up says so itself: `reverse` shows `Result` implies the Hypothesis. The hypothesis is passed straight through, and the only real work is a Mathlib-level bound on how fast space can grow. That is formalization bookkeeping, not mathematics that follows from the wild assumption. Nothing is learned beyond P = PSPACE itself.

**Novelty: known.** That time bounds space (DTIME(t) ⊆ DSPACE(t)), and therefore that P = TISP(poly, poly), are textbook facts (Sipser; Arora–Barak, ch. 4). So "PSPACE ⊆ TISP(poly, poly) ⟺ P = PSPACE" is immediate. One search (DTIME ⊆ DSPACE, P = PSPACE, TISP) found no paper that states this exact equivalence, which is expected for a fact this trivial. The PSPACE page on Wikipedia gives the standard background.

**Verdict:** not worth keeping. It is a tautological restatement of the hypothesis.

Sources:
- [Wikipedia: PSPACE](https://www.Wikipedia.com/wiki/PSPACE)
- [arXiv 2502.17779](https://www.arxiv.org/pdf/2502.17779)
- [arXiv 2311.01184 (time–space correspondence)](https://arxiv.org/pdf/2311.01184)
