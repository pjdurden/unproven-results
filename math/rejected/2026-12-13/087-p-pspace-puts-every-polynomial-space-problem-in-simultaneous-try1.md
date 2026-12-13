# P = PSPACE puts every polynomial-space problem in simultaneous polynomial time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [087-p-pspace-puts-every-polynomial-space-problem-in-simultaneous-try1.lean](087-p-pspace-puts-every-polynomial-space-problem-in-simultaneous-try1.lean)

## Result
Assume P = PSPACE. Take any decision problem that some finite Mathlib TM2 machine solves in polynomial space. That machine need not halt quickly. Then one single machine decides the problem and meets two bounds at once:
1. it halts with the correct answer within q(|a|) steps, and
2. every configuration on its run uses at most p(|a|) stack cells.

Here p and q are fixed polynomials. In complexity-class terms this says PSPACE ⊆ TISP(poly, poly). A polynomial-space machine on its own can run for exponentially many steps.

## How it follows from the hypothesis
1. Let `f` be in PSPACE. The hypothesis gives a TM2 machine `P` that computes `f` within `T(|a|)` steps, where `T = P.time`.
2. **Bounded growth per step.** `pushes q` is the largest number of `push` instructions on any branch of the statement `q`. One call to `stepAux q` adds at most `pushes q` cells to the total stack size (`size_update_le`, `size_stepAux`). Let `B = maxPush` be the sum of `pushes` over all labels. Then every machine step `x ↦ y` satisfies `cfgSize y ≤ cfgSize x + B` (`step_size`).
3. **Initial size.** The starting configuration holds only the input, on stack `k₀`. So its size is at most `|a|` (`init_stk_len`, `init_size`).
4. **Size along the run.** By induction on the number of steps, any configuration reached after `n` steps has size at most `|a| + n·B` (`iter_bound`).
5. **Nothing is reachable after halting.** The machine reaches its halt configuration after `s ≤ T(|a|)` steps. A halt configuration has no label, so the next step returns `none`, and every later iterate is `none` (`iter_none`, `iter_after_halt`). So any reachable configuration is reached after `n ≤ s ≤ T(|a|)` steps.
6. Combining steps 4 and 5, every reachable configuration has size at most the polynomial `X + T·B` evaluated at `|a|`. So the machine `P` meets the time bound `T` and the space bound `X + T·B` together.

## Why the hypothesis is needed
A polynomial-space machine may run for exponentially many steps in the input length, and nothing in the definitions limits its running time. The Result says every such problem has a polynomial-time decider. If you drop the space bound from the Result, what remains is membership in P, so the Result implies the Hypothesis (`reverse`). A proof of the Result without the hypothesis would therefore prove P = PSPACE, which is open.

What the Result adds beyond the bare hypothesis is the space bound in steps 2 to 5. Getting it needs a step-by-step analysis of how much one TM2 step can grow the stacks, and of what happens after the machine halts.

```lean
/-- `f` is decided by one finite TM2 machine that simultaneously halts within polynomially
many steps and uses polynomially many stack cells in every configuration of its run. -/
def InTISP (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (q.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

/-- Every polynomial-space decision problem is decidable in simultaneous polynomial time
and polynomial space. -/
def Result : Prop := ∀ f : List Bool → Bool, InPSPACE f → InTISP f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping.** The Result is just the hypothesis plus the fact that time bounds space.

- **MATCH.** The English says the same thing as the Lean `Result`: every function in `InPSPACE` has a single TM2 machine that meets both a polynomial time bound and a polynomial bound on stack cells along its run. It doesn't claim anything beyond that.
- **FROM_WILD.** The hypothesis is used once and in a trivial way: it hands over a polynomial-time machine for `f`. The rest of the proof (steps 2–6) shows that a machine running for T steps can't grow its stacks by more than a constant B per step, so its space stays under |a| + T·B. That is the textbook fact TIME(t) ⊆ SPACE(O(t)), i.e. P ⊆ TISP(poly, poly) with no hypothesis needed. The real content is that bookkeeping lemma about TM2 machines, which holds unconditionally. The `reverse` direction (Result ⇒ Hypothesis) makes it worse: the Result is just a restatement of P = PSPACE ("PSPACE ⊆ P ⊆ TISP(poly,poly)"). Its space half is the known unconditional fact and its time half is the hypothesis. Nothing new follows from the wild assumption.
- **NOVELTY.** Both "time bounds space" (a machine running for T steps touches at most O(T) cells) and the DTISP / TISP class definitions are standard (Complexity Zoo; Wikipedia, P article). P ⊆ PSPACE is proved by exactly this argument. The search didn't find the exact statement "P ⊆ TISP(poly,poly)" written out, but it follows immediately from the standard inclusion. The only possibly new thing is the Mathlib TM2 formalisation of the step-size lemma (`step_size`, `iter_bound`, `iter_after_halt`). That might be worth contributing to Mathlib as an unconditional lemma, but as a conditional result it adds nothing.
- Search: "TIME(t) ⊆ SPACE(t) P subset TISP(poly, poly) time bounds space Turing machine".

Sources:
- [Complexity Zoo – DTISP](https://satoshihada.github.io/complexity-zoo/ComplexityZoo_D_dtisp.html)
- [Complexity Zoo – SC](https://satoshihada.github.io/complexity-zoo/ComplexityZoo_S_sc.html)
- [Wikipedia – P (complexity)](https://EN.wikipedia.com/wiki/PTIME)
- [Wikipedia – SC (complexity)](https://www.wikipedia.org/wiki/SC_(complexity))
- [Aaronson, Why Philosophers Should Care About Computational Complexity](https://arxiv.org/pdf/1108.1791)
- [Gasarch, time classes notes (UMD)](https://cs.umd.edu/~gasarch/COURSES/452/S25/notes/timeclasses.pdf)
- [Williams 2025, time–space simulation](https://www.arxiv.org/pdf/2502.17779)
