# P = PSPACE: every polynomial-space problem is decided in polynomial time and polynomial space at once

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [087-p-pspace-every-polynomial-space-problem-is-decided-in-polyno-try1.lean](087-p-pspace-every-polynomial-space-problem-is-decided-in-polyno-try1.lean)

## Result
Suppose a decision problem on binary strings is solved by a finite multi-stack Turing machine (Mathlib's `FinTM2`) that halts on every input and uses polynomial space. Then there is a single machine and two polynomials `t` and `s` with these properties. On every input `a`, the machine outputs `[f a]` within `t(|a|)` steps. Every configuration of that run uses at most `s(|a|)` stack cells in total.

So time and space do not trade off: one machine stays within both polynomial budgets.

## How it follows from the hypothesis
1. Apply the Hypothesis to `f`. This gives a polynomial-time machine `P` whose run reaches a halted configuration after some `st ≤ t(|a|)` steps.
2. `pushCount` counts the push instructions on the longest branch of a statement. Induction on the statement shows that one execution of `stepAux` adds at most `pushCount q` symbols to each stack (`stepAux_len`).
3. Sum this over the finitely many stacks (`cfgSize_stepAux`). Then bound `pushCount (m l)` by its sum over all labels. Together these show that one machine step adds at most a constant `stepGrowth` to the total size, and that constant depends only on the machine (`cfgSize_step`).
4. By induction, after `n` steps the size is at most the initial size plus `n * stepGrowth` (`cfgSize_iter`).
5. The initial configuration holds only the input, so its size is `|a|` (`cfgSize_initList`).
6. A halted configuration steps to `none`, and `none` stays `none`. So any configuration reached after `n` steps satisfies `n ≤ st ≤ t(|a|)` (`iter_none`, `iter_le_of_halt`).
7. Steps 4 to 6 together show that every reachable configuration has size at most `|a| + stepGrowth * t(|a|)`. This is the polynomial `s = X + C stepGrowth * t`.

The converse also holds (`reverse`). If you drop the space bound from a Result machine, what remains is a polynomial-time machine. So Result and the Hypothesis are equivalent.

## Why the hypothesis is needed
In particular, Result says every PSPACE problem has a polynomial-time machine. That is PSPACE ⊆ P, which is open. Steps 2 to 7 show only that polynomial time already gives polynomial space. The fast machine in step 1 comes from the Hypothesis. The original machine may take exponentially many steps, and nothing else here turns it into a fast one.

```lean
/-- `f` is decided by one finite TM2 machine that halts within polynomial time and whose
whole run uses only polynomially many stack cells. -/
def InTimeSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (t s : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (t.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ s.eval a.length

def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InTimeSpace f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The body of the English claim describes Result correctly. The title still overclaims. It labels the Result "P = PSPACE", but the Lean Result only proves one direction, PSPACE ⊆ (poly time ∧ poly space). It says nothing about P ⊆ PSPACE, and the English itself admits that direction is "already known" but not formalised here. The title states more than Result proves, so under the strict reading the answer is NO.
- **FROM_WILD:** Result is the Hypothesis plus one well-known fact: a machine that runs in time t uses at most |a| + C·t stack cells. Steps 2–7 of the proof only show that fact (DTIME(t) ⊆ DSPACE(O(t))). The proof also gives the `reverse` direction, so Result ⇔ Hypothesis, which makes Result a restatement of the hypothesis. The hypothesis does carry all the open content (PSPACE ⊆ P), but it is used only as a black box. Its output is then padded with a textbook bound. The criteria count a restatement as NO.
- **NOVELTY:** The extra content, that time bounds space, is a standard textbook fact (DTIME(t) ⊆ DSPACE(t), hence P ⊆ PSPACE). Sharper versions are also known: Hopcroft–Paul–Valiant (DTIME(t) ⊆ DSPACE(t/log t)) and Williams (DTIME(t) ⊆ DSPACE(√(t log t))). The conditional statement "P = PSPACE ⇒ PSPACE problems are decidable in simultaneous poly time and poly space" follows from these at once. It is known folklore.
- **Searches:** one query: "DTIME(t) subset DSPACE(t) Turing machine time bounds space P subset PSPACE". Sources: [Regan, Buffalo – inclusions](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf), [Liverpool COMP309 lecture](https://cgi.csc.liv.ac.uk/~michele/TEACHING/COMP309/2005/Lec9.2.4.pdf), [Regan lecture 10/30/23](https://cse.buffalo.edu/~regan/cse491596/CSE491596lect103023.pdf), [CACM – You need much less memory than time](https://cacm.acm.org/blogcacm/you-need-much-less-memory-than-time), [UMD time classes notes](https://cs.umd.edu/~gasarch/COURSES/452/S25/notes/timeclasses.pdf), [StFX complexity hierarchy notes](https://people.stfx.ca/tjsmith/lec/F23CSCI541/F23CSCI541LecComplexityHierarchyPart2.pdf).
- **Verdict:** Not worth keeping. It is the hypothesis re-dressed with the trivial time-bounds-space lemma.
