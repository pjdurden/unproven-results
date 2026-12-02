# P = PSPACE gives every polynomial-space problem one algorithm that is polynomial in both time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [087-p-pspace-gives-every-polynomial-space-problem-one-algorithm-try1.lean](087-p-pspace-gives-every-polynomial-space-problem-one-algorithm-try1.lean)

## Result
Assume every problem decidable in polynomial space is decidable in polynomial time. Then every such problem has a single finite TM2 machine that does both of these things:
- it decides the problem within a polynomial number of steps, and
- every configuration on its run, on every input, uses a polynomial number of stack cells.

Put differently, PSPACE is contained in TISP(poly, poly). The bound found is space ≤ |a| + T(|a|)·B, where T is the machine's time polynomial and B is a constant read off the program.

## How it follows from the hypothesis
1. Take a problem f in PSPACE. The hypothesis gives a polynomial-time machine M for f, with time polynomial T.
2. **Per-statement push bound.** Define `pushBound` on TM2 statements: the largest number of `push` instructions on any branch. `stepAux_len`: running one statement makes each stack grow by at most `pushBound` of that statement. Pops only shorten a stack. Peek, load and branch leave the stacks alone.
3. **Per-step bound.** Let `stepBound M` be the largest `pushBound` over the finitely many labels. `step_len` and `step_size`: one machine step raises the total size by at most B = |K|·stepBound, where |K| is the number of stacks.
4. **Iterating.** `iter_bound`: after n steps the size is at most the starting size plus n·B.
5. **Initial size.** `initList_size`: the starting configuration has size exactly |a|, because only the input stack is non-empty.
6. **Nothing after halting.** M reaches a halting configuration, which has label `none`, at step k ≤ T(|a|). One more step gives `none`, and `none` stays `none` (`iter_none`). So `iter_le` shows that any configuration reached at step n has n ≤ k.
7. Putting it together: every reached configuration has size ≤ |a| + T(|a|)·B. That is the value at |a| of the polynomial T·C(B) + X.

## Why the hypothesis is needed
Result says in particular that every PSPACE problem is in P. So proving Result without the hypothesis would settle P versus PSPACE, which is open. The `reverse` theorem proves this formally: Result implies Hypothesis. The hypothesis only supplies a fast machine. The fact that a fast TM2 machine also stays small in space is shown in steps 2 to 6.

```lean
/-- `f` has one TM2 machine that decides it in polynomial time and whose every reachable
configuration uses polynomially many stack cells. -/
def InTISP (f : List Bool → Bool) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∃ q : Polynomial ℕ, ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
        cfgSize M.tm c ≤ q.eval a.length

/-- Every polynomial-space decision problem is decided by a single machine running
simultaneously in polynomial time and polynomial space. -/
def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InTISP f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`. Under P = PSPACE, every PSPACE problem has one TM2 machine that runs in polynomial time and whose reachable configurations, on every input, use polynomially many stack cells. The specific bound |a| + T·B is only how the proof gets there, and it does not overstate the theorem.
- **FROM_WILD: NO.** `Result` is just the hypothesis restated, plus a standard fact. Its conclusion `InTISP f` includes `InP f`, so `Result` implies `Hypothesis`, and the submission's own `reverse` theorem proves exactly that. The only other ingredient is the textbook fact that a polynomial-time machine uses only polynomial space: each step adds at most a constant number of cells, so DTIME(t) ⊆ DSPACE(t) and P ⊆ DTISP(poly, poly). The hypothesis only supplies the fast machine, and steps 2–6 re-prove that known fact for Mathlib's TM2 model. That is a modelling detail, not a consequence of the wild assumption. So the content is "Hypothesis ∧ (P ⊆ TISP(poly,poly)) ⇒ PSPACE ⊆ TISP(poly,poly)", which is equivalent to the hypothesis itself. The Lean formalization of the TM2 push-bound may be a useful library lemma, but it is not a new mathematical result.
- **NOVELTY: KNOWN.** DTIME[t] ⊆ DSPACE[t] for t(n) ≥ n is standard (Immerman's lecture notes, Theorem 5.5; Regan's CSE491/596 notes). DTISP(t, s) is a standard class (Complexity Zoo). P ⊆ DTISP(poly, poly) follows at once from these, so PSPACE ⊆ DTISP(poly, poly) under P = PSPACE is folklore. My search found no source that states it explicitly, which is expected for something this immediate.
- **Verdict:** Not worth keeping as a consequence of the hypothesis. It is a restatement of the hypothesis padded with a textbook fact.

Sources:
- [Immerman, CS601 Lecture 5 (UMass)](https://people.cs.umass.edu/~immerman/cs601/lect5.pdf)
- [Regan, CSE491/596 inclusions (Buffalo)](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf)
- [Regan, CSE491/596 Lecture: Time and Space Complexity Classes](https://cse.buffalo.edu/~regan/cse491596/CSE491596lect110920.pdf)
- [Complexity Zoo: DTISP](https://satoshihada.github.io/complexity-zoo/ComplexityZoo_D_dtisp.html)
- [ECCC Report 2022/093](https://eccc.weizmann.ac.il/report/2022/093/download)
