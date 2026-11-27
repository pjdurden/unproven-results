# Problems decided by stack machines that never grow their storage are in P

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [087-problems-decided-by-stack-machines-that-never-grow-their-sto-try2.lean](087-problems-decided-by-stack-machines-that-never-grow-their-sto-try2.lean)

## Result
Take a deterministic multi-stack machine (a Mathlib `FinTM2`) that is **non-growing**: no single step, from any configuration, increases the total number of cells on its stacks. Suppose such a machine halts on every binary input `a` with output `[f a]`. Then `f` can be decided in polynomial time.

Non-growing machines are deterministic linear-bounded machines. Two stacks can simulate a tape that holds exactly the input cells, because moving the head pops one stack and pushes the other. The other stacks can use any finite alphabet. Such a machine can run for exponentially many steps, for example by counting through all binary words of the input's length while staying inside the input's cells. So the Result says that deterministic linear-space computation in this stack model never needs more than polynomial time.

## How it follows from the hypothesis
1. **Initial size equals input length** (`initList_stk_len`, `initList_stk_self`, `initList_stk_ne`, `cfgSize_initList`). In the initial configuration for input `s`, stack `k₀` holds `s` and every other stack is empty. The proof splits on `k = k₀` and handles the dependent cast in `Turing.initList`. The sum over stacks then collapses to its `k₀` term (`Finset.sum_eq_single_of_mem`), so `cfgSize` of the initial configuration is `s.length`.
2. **Size never rises along the run** (`size_along_run`). This is an induction on `n`: if the `n`-th iterate of `flip bind step` from `some c₀` is `some c`, then `cfgSize c ≤ cfgSize c₀`. In the step for `n + 1`, the `n`-th iterate cannot be `none`, because `bind` keeps `none` as `none`. So it is some `c₁` with `step c₁ = some c`. Non-growth gives `cfgSize c ≤ cfgSize c₁`, and the induction hypothesis gives `cfgSize c₁ ≤ cfgSize c₀`.
3. **The machine runs in polynomial space.** Steps 1 and 2 bound every configuration on the run by `a.length`, which is the polynomial `X` evaluated at the input length. The input is mapped letter by letter, so `List.length_map` gives the same length. Together with the assumed halting and output, this is exactly `InPSPACE f` with `p = X`.
4. **Apply P = PSPACE.** The hypothesis turns `InPSPACE f` into `InP f`.

## Why the hypothesis is needed
A non-growing machine is limited in space but not in time. It can run for a number of steps exponential in the input length and halt only at the end. Whether every deterministic linear-space problem (DSPACE(n), the deterministic context-sensitive languages) is in P is an open problem. DSPACE(n) and P are known to be different classes, but neither is known to contain the other. A proof of the Result without the hypothesis would settle one of these inclusions. The proof uses the hypothesis to exchange a space bound, which is easy to check here, for a time bound, which no known argument provides.

```lean
/-- A TM2 machine is non-growing if no single step, from any configuration, increases the
total number of stack cells in use. -/
def NonGrowing (tm : Turing.FinTM2) : Prop :=
  ∀ c c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    Turing.TM2.step tm.m c = some c' → cfgSize tm c' ≤ cfgSize tm c

/-- Every decision problem decided by a halting non-growing stack machine (a deterministic
linear-bounded machine) is decidable in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool),
    NonGrowing M.tm →
    (∀ a : List Bool, Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    InP f
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
