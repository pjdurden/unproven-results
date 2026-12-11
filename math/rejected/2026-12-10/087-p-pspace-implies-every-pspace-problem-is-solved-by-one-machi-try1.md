# P = PSPACE implies every PSPACE problem is solved by one machine that is polynomial in both time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [087-p-pspace-implies-every-pspace-problem-is-solved-by-one-machi-try1.lean](087-p-pspace-implies-every-pspace-problem-is-solved-by-one-machi-try1.lean)

## Result
Assume every polynomial-space problem is in P. Let f be a decision problem on binary strings that some finite TM2 machine solves in polynomial space, with no limit on its running time. Then there is a single finite TM2 machine M and polynomials t and s such that, on every input a:
- M halts with output `[f a]` within t(|a|) steps, and
- every configuration on M's run uses at most s(|a|) stack cells in total.

In complexity terms, PSPACE ⊆ TISP(poly, poly): one machine meets both bounds at once. The proof gives the space bound explicitly as s = X + C·t, where C is a constant read off the machine's program.

## How it follows from the hypothesis
1. **`pushes`, `stepBound`.** Each TM2 statement gets a push count: the number of `push` nodes in its tree. A machine's step bound C is the sum of these counts over its finitely many labels.
2. **`sum_update_le`.** If one stack is replaced by a list at most d cells longer, the total stack size grows by at most d.
3. **`stepAux_size`.** By induction on the statement, executing a statement raises the total stack size by at most its push count. A `push` adds one cell, a `pop` removes at most one, and every other statement leaves the stacks unchanged.
4. **`step_size`.** So one machine step raises the configuration size (`cfgSize`) by at most C.
5. **`iter_size`.** By induction on n, any configuration reached after n steps has size at most (starting size) + n·C.
6. **`init_len`, `init_size`.** The initial configuration on input a has size exactly |a|.
7. **`halted_bound`.** The halting configuration has no label, so the next step gives `none`, and `none` stays `none` forever. So if the run reaches the halting configuration at step m, any step n that still yields a configuration satisfies n ≤ m.
8. **`main`.** The hypothesis turns the polynomial-space f into a machine P that halts within t(|a|) steps. By steps 5 to 7, every configuration on its run has size at most |a| + C·t(|a|), which is the value of the polynomial X + C·t at |a|.
9. **`reverse`.** Conversely, the Result directly gives a polynomial-time machine for every PSPACE problem. So the Result is exactly as strong as P = PSPACE.

## Why the hypothesis is needed
A PSPACE machine may run for exponentially many steps, and nothing in the definition of PSPACE bounds its running time. The hypothesis is the only source of a time bound here. The `reverse` theorem proves that Result implies Hypothesis, so proving Result outright would prove P = PSPACE, which is open.

```lean
/-- `f` is decided by one finite TM2 machine that halts within polynomial time and whose run
uses only polynomially many stack cells, both measured in the input length. -/
def InPTimeSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (t s : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (t.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ s.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InPTimeSpace f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- MATCH: The English says that if every PSPACE problem is in P, then one TM2 machine meets a polynomial time bound and a polynomial space bound at the same time. That is exactly Result under Hypothesis. The extra detail s = X + C·t is just the witness the proof builds, so it doesn't overclaim.
- FROM_WILD: NO. The hypothesis is used once, to get a polynomial-time machine. After that, the whole proof (`stepAux_size`, `step_size`, `iter_size`, `halted_bound`) is the standard fact that a machine running t steps uses at most |input| + C·t cells, i.e. DTIME(t) ⊆ DSPACE(O(n + t)). That is textbook material, and it's also how P ⊆ PSPACE is proved. The proof's own `reverse` lemma shows that Result implies Hypothesis, so Result is just P = PSPACE restated with a free space bound attached. It is not a consequence of the hypothesis; it is the hypothesis plus a known lemma. Nothing new follows from the wild part.
- NOVELTY: KNOWN. Time bounding space (DTIME(t) ⊆ DSPACE(t)) is a standard textbook result. The search turned up nothing that names this exact TISP phrasing, but none is needed: it is the trivial direction combined with the assumption.
- Verdict: don't keep it. It's a correct formalization of a tautology-level corollary.

Sources:
- [Regan, CSE596 inclusions](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf)
- [Gasarch, time classes notes](https://cs.umd.edu/~gasarch/COURSES/452/S25/notes/timeclasses.pdf)
- [Liverpool COMP309 lecture](https://cgi.csc.liv.ac.uk/~michele/TEACHING/COMP309/2005/Lec9.2.4.pdf)
- [CACM: You need much less memory than time](https://cacm.acm.org/blogcacm/you-need-much-less-memory-than-time)
