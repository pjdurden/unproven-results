# P = PSPACE puts every halting machine whose memory never grows in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [087-p-pspace-puts-every-halting-machine-whose-memory-never-grows-try1.lean](087-p-pspace-puts-every-halting-machine-whose-memory-never-grows-try1.lean)

## Result
Take a finite multi-stack Turing machine (Mathlib's `FinTM2`) whose input and output alphabets are binary. Assume two things:
- it halts on every input `a` with output `[f a]`;
- no single step increases the total number of cells across its stacks.

Then `f` is in P: some finite TM2 machine computes `f` in time polynomial in the input length.

Put another way, a deterministic machine that works only in the space its input already occupies can decide only polynomial-time problems. That is the inclusion DSPACE(n) ⊆ P, stated as a condition on each step of the machine. The condition is local and never bounds the space of a whole run. Such a machine may still run for exponentially many steps. For example, it can count through every binary string of the input's length.

## How it follows from the hypothesis
1. (`iter_le`) If no step increases `cfgSize`, then every configuration reached from a start configuration `c0` has `cfgSize ≤ cfgSize c0`. The proof is by induction on the number of iterations of `flip bind step`. A run that has already halted stays at `none`, so it cannot reach `some c`. A run that is still going takes one more step, which does not increase the size, and the induction hypothesis covers the rest.
2. (`initList_size`) The start configuration on input `s` puts `s` on stack `k₀` and leaves every other stack empty. So its `cfgSize` equals `s.length`, computed with `Finset.sum_eq_single` at `k₀`.
3. (`main`) Steps 1 and 2 show that, for each input `a`, every configuration on the run uses at most `(a.map _).length = a.length = X.eval a.length` cells. The machine also halts with the right output, so `InPSPACE f` holds with the polynomial `X`.
4. Applying the hypothesis to `f` gives `InP f`.

## Why the hypothesis is needed
Without the hypothesis, the Result says that deterministic linear-space computation fits inside polynomial time, and that is an open problem. It is known that DSPACE(n) ≠ P, but nobody knows whether either class contains the other. A machine whose stacks never grow can still run for exponentially many steps before it halts. So no direct simulation gives a polynomial time bound, and proving the Result outright would be a new collapse theorem.

The Lean proof uses the hypothesis only once, in step 4. Steps 1 to 3 just show that such a machine meets the polynomial space bound.

```lean
/-- No single step of the machine increases the total number of stack cells. -/
def StepNonGrowing (tm : Turing.FinTM2) : Prop :=
  ∀ c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    Turing.TM2.step tm.m c = some c' → cfgSize tm c' ≤ cfgSize tm c

/-- Every Boolean function computed by a halting finite TM2 machine whose steps never
increase its total stack length is computable in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool),
    StepNonGrowing M.tm →
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    InP f
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
