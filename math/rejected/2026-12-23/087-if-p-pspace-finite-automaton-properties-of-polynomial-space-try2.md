# If P = PSPACE, finite-automaton properties of polynomial-space control traces are decidable in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [087-if-p-pspace-finite-automaton-properties-of-polynomial-space-try2.lean](087-if-p-pspace-finite-automaton-properties-of-polynomial-space-try2.lean)

## Result

Take any decision procedure `M` that runs in polynomial space and always halts with output `[f a]`. A finite automaton watches the run. At the start of each step it reads the instruction label `M` is about to execute and the value of `M`'s finite internal state. When `M` halts, any function `acc` turns the automaton's final state into a bit. Result says this bit, as a function of the input, is decidable in polynomial time.

Some special cases:
- the parity of `M`'s running time;
- whether `M` ever executes a given instruction;
- how many times, mod m, `M` passes through a given loop head.

`traceState M δ q₀ a n` is the automaton's state after it has read the first `n` steps of the run on `a`. `g a` must equal `acc` of that state at the step where `M` halts.

## How it follows from the hypothesis

1. `liftStmt` rewrites every instruction of `M`. It acts on the first component of the state `σ × Q` and leaves the automaton component alone. Each `halt` becomes four moves: pop the output stack, push the encoded bit `acc q`, reset the automaton component to `q₀`, then halt.
2. `monTM` is the product machine. It has the same stacks, alphabets and labels as `M`, and its state is `σ × Q`. Each label first runs `load (s ↦ (s.1, δ s.2 l s.1))` and then the lifted instruction. `monAux` packages it with `M`'s input and output alphabets.
3. `stepAux_lift`, by induction on statements: running a lifted statement from `(v, q)` gives `liftCfg q` of the original result. A running configuration keeps its stacks and pairs its state with `q`. A halted one gets the bit on its output stack and its automaton component reset.
4. `sim`, by induction on `n` using `iterCfg_succ`: the `n`-th configuration of the product machine is `liftCfg (traceState n)` of `M`'s `n`-th configuration.
5. `liftCfg_haltList`, using `haltList_stk_self` and `haltList_stk_ne`: lifting `M`'s final configuration `haltList [x]` gives exactly `haltList [out q]` for the product machine. So the product machine halts in the format Mathlib requires, with output `[acc (traceState N)]`.
6. `cfgSize_liftCfg` and `sum_update_le`: each lifted configuration uses at most one more cell than the matching configuration of `M`. So the product machine runs in space `p + 1` and decides `g a := acc (traceState a (N a))`, where `N a` is `M`'s halting time. That is, `g` is in PSPACE.
7. The hypothesis turns `InPSPACE g` into `InP g`.
8. `iterCfg_after_halt` and `halt_unique`: a run halts at only one step. So whenever `iterCfg M a n` is a halted configuration, `n = N a` and `g a = acc (traceState M δ q₀ a n)`.

## Why the hypothesis is needed

In general, computing this bit is PSPACE-hard, so Result cannot be proved without settling P versus PSPACE. Take any PSPACE machine for `f`. Change its halt instruction so that when the output is `true`, it first jumps to a fresh label, and that label then halts. The automaton that asks "was the fresh label ever executed" now decides `f`. So Result implies P = PSPACE. Without the hypothesis, steps 1 to 6 only show that each such bit is computable in PSPACE. Polynomial time enters only at step 7.

```lean
/-- The configuration after `n` steps of `M` on input `a` (or `none` after halting). -/
def iterCfg (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) (n : ℕ) :
    Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  (flip bind (Turing.TM2.step M.tm.m))^[n]
    (some (Turing.initList M.tm (a.map M.inputAlphabet.symm)))

/-- One automaton move: on a running configuration, read its label and internal state. -/
def monStep (tm : Turing.FinTM2) {Q : Type} (δ : Q → tm.Λ → tm.σ → Q) (q : Q)
    (c : Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ)) : Q :=
  match c with
  | some ⟨some l, v, _⟩ => δ q l v
  | _ => q

/-- State of the watching automaton after it has read the first `n` steps of the run. -/
def traceState (M : Turing.TM2ComputableAux Bool Bool) {Q : Type}
    (δ : Q → M.tm.Λ → M.tm.σ → Q) (q₀ : Q) (a : List Bool) : ℕ → Q
  | 0 => q₀
  | n + 1 => monStep M.tm δ (traceState M δ q₀ a n) (iterCfg M a n)

/-- For every polynomial-space decision machine and every finite automaton reading its
control trace (label and internal state at each step), the automaton's verdict at
halting time is decidable in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        iterCfg M a n = some c → cfgSize M.tm c ≤ p.eval a.length) →
    ∀ (Q : Type) [Fintype Q] (δ : Q → M.tm.Λ → M.tm.σ → Q) (q₀ : Q) (acc : Q → Bool),
      ∃ g : List Bool → Bool, InP g ∧
        ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
          iterCfg M a n = some c → c.l = none → g a = acc (traceState M δ q₀ a n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text describes Result accurately. The automaton reads (label, internal state) at each running step, `acc` is applied to its state at the halting step, and `g ∈ P`. One small overstatement: "whether `M` ever executes a given instruction" really means a given top-level *label*. The automaton cannot see sub-statements inside a label's body. The worked examples (parity of running time, loop counts mod m) do fit. The "If P = PSPACE" in the title describes Hypothesis → Result, which is fair.

FROM_WILD is NO because the hypothesis is used once, applied to a single function, and that is the only use. Steps 1–6 are a routine closure argument: running a PSPACE machine alongside a finite automaton stays in PSPACE, at a cost of one extra cell. That makes `g` a PSPACE function by construction, and step 7 applies `Hypothesis g`. So the theorem amounts to "P = PSPACE ⇒ this particular PSPACE function is in P", which is a special case of the hypothesis. The proposer's own "Why the hypothesis is needed" section shows Result ⇔ P = PSPACE through the fresh-label trick, so Result is a disguised restatement of the hypothesis, not a consequence of it. The only real content is the closure property, and that is textbook material: complexity classes are robust under finite-state product constructions. It says nothing new about what P = PSPACE would imply. Not worth keeping.

Search: "P = PSPACE implies finite automaton property of Turing machine computation trace decidable polynomial time". It turned up no paper stating this exact formulation. I'm still marking it KNOWN because it is a direct, folklore-level consequence of the definitions plus closure of PSPACE. Related but different sources: [arXiv 2602.10073](https://arxiv.org/pdf/2602.10073), [UCM TR-01-25](https://www.ucm.es/dsic-1-1/file/tr-01-25), [Wikipedia: PSPACE](https://en.wikipedia.org/wiki/PSPACE), [Indiana space-complexity notes](https://www.cs.indiana.edu/classes/b501/23space.pdf).
