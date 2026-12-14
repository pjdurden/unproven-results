# Under P = PSPACE, every polynomial-space problem is solvable by a single machine that is polynomial in both time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [087-under-p-pspace-every-polynomial-space-problem-is-solvable-by-try1.lean](087-under-p-pspace-every-polynomial-space-problem-is-solvable-by-try1.lean)

## Result
Suppose a binary decision problem f is decided by a finite multi-stack Turing machine (Mathlib's `TM2`) that halts on every input and keeps its total stack contents polynomially bounded along every run. Then there is one machine M and one polynomial q such that, on every input a:

- M halts with output `[f a]` within q(|a|) steps, and
- every configuration M reaches on a has total stack contents of size at most q(|a|).

So "polynomial space" improves to "polynomial time and polynomial space at the same time, on the same machine". This is the class TISP(poly, poly). The converse also holds (`reverse` below), so the Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. `pushCount` counts the `push` instructions in a statement tree. `stepAux_size`: carrying out one statement `q` adds at most `pushCount q` to the total stack size. A `push` adds one cell and a `pop` removes at most one. `peek`, `load`, `goto` and `halt` leave the stacks unchanged, and `branch` is bounded by the sum of its two branches. The bookkeeping lemma `sum_update_le` handles each update to a single stack.
2. `stepBound tm` is the sum of `pushCount` over all labels of the finite machine. `step_size`: one machine step increases `cfgSize` by at most `stepBound tm`.
3. `initList_size`: the initial configuration has size exactly the input length.
4. `iter_size`: by induction, any configuration reached after n steps has size at most |a| + n · stepBound.
5. `iter_le_of_halt`: once the run reaches a halting configuration at step k, every later iterate is `none`. So any configuration that is actually reached appears at some step n ≤ k.
6. `main`: from `InPSPACE f`, the hypothesis gives a machine T that decides f within time t(|a|). Let q = t + X + t · C(stepBound). The machine halts within at most t ≤ q steps, which gives the time bound. Any reached configuration appears at a step n ≤ steps ≤ t(|a|), so its size is at most |a| + t(|a|) · stepBound ≤ q(|a|).
7. `reverse`: dropping the space bound from the Result leaves exactly a `TM2ComputableInPolyTime` witness, so the Result implies the Hypothesis.

## Why the hypothesis is needed
On its face, a polynomial-space machine can run for exponentially many steps, and that is the gap between the two classes. The Result requires a polynomial bound on halting time for every problem in PSPACE, and by `reverse` it implies P = PSPACE outright. Proving it without the hypothesis would therefore settle the open question. The hypothesis supplies the fast machine, and steps 1 to 5 show that a fast machine is automatically small in space too.

```lean
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (q.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ q.eval a.length
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says what `Result` says: for every f in PSPACE there is one machine M and one polynomial q such that M halts with output `[f a]` within q(|a|) steps, and every configuration M reaches on a has total stack size at most q(|a|). The extra remark that `reverse` gives the converse is a separate lemma and doesn't widen the claim. One thing to flag: the time and space bounds sharing the same polynomial q costs nothing, because you can just take the larger of the two.
- **From_wild: NO.** The Result is a restatement of the hypothesis plus a standard textbook fact. The hypothesis gives a polynomial-time machine. The rest (steps 1–5: each step adds at most a constant number of stack cells, so a machine running t steps uses at most |a| + C·t space) is the well-known inclusion DTIME(t) ⊆ DSPACE(t), which is the usual reason P ⊆ PSPACE. All the wild content is spent in one move, "take the P machine the hypothesis gives," and everything after that is bookkeeping about the model. The write-up's own `reverse` lemma shows Result ⇔ Hypothesis, so it is a reformulation: "PSPACE ⊆ TISP(poly, poly)" is just another way of writing "PSPACE ⊆ P," since a polynomial-time machine is automatically polynomial-space. Nothing new is learned about the consequences of P = PSPACE.
- **Novelty: KNOWN.** I ran one search: "DTIME(t) subset DSPACE(t) … P ⊆ PSPACE TISP". Course notes from Oxford and Colorado give the time-into-space simulation and explain it the same way (a machine touches at most one new cell per step), and the Buffalo notes list the chain L ⊆ NL ⊆ P ⊆ NP ⊆ PSPACE. None of the results mention TISP by name, but that adds nothing: TISP(poly, poly) = P exactly, because of that same inclusion. The Lean formalization over Mathlib's TM2 machines may be new as engineering work. As mathematics it isn't.
- **Verdict:** Not worth keeping as a consequence of P = PSPACE. It's equivalent to the hypothesis by a standard lemma.

Sources:
- [Oxford, Goldberg, Computational Complexity slides 7](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/2021-22/slides7.pdf)
- [Colorado Math 6010, class 30](https://math.colorado.edu/~mayr/teaching/math6010spring21/class30.pdf)
- [Buffalo CSE596 inclusions](https://cse.buffalo.edu/faculty/regan/cse491596/CSE596inclusions.pdf)
- [Yale CS460 time/space notes](https://zoo.cs.yale.edu/classes/cs460/timespace.pdf)
