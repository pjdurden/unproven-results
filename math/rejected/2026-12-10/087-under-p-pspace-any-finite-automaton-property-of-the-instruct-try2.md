# Under P = PSPACE, any finite-automaton property of the instruction sequence of a halting polynomial-space TM2 machine can be decided in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [087-under-p-pspace-any-finite-automaton-property-of-the-instruct-try2.lean](087-under-p-pspace-any-finite-automaton-property-of-the-instruct-try2.lean)

## Result

Take a finite TM2 machine that halts on every binary input with a one-symbol output and uses only polynomially many stack cells. On each input its run executes a sequence of program labels, called the instruction trace. That trace can be exponentially long.

Take any finite automaton that reads labels: a finite state set, a transition `δ`, a start state `s₀` and an accepting map `acc`. Let `g a` be whether the automaton accepts the trace of the run on `a`. If P = PSPACE, then `g` is in P.

Some special cases that become decidable in polynomial time:
- the parity of an exponentially long running time,
- whether a given instruction is ever executed,
- whether instruction A runs before instruction B.

## How it follows from the hypothesis

1. **Instrumenting each statement (`trStmt`).** Each statement is rewritten to work on the state set `σ × S`, where `S` holds the automaton state.
   - Every `goto` first feeds its target label to the automaton.
   - Every `halt` pops the output stack, pushes the symbol for `acc` of the current automaton state, and resets the automaton component.
2. **One instruction block simulates exactly (`stepAux_tr`).** This is proved by induction on statements. Running the rewritten block from `(v, d)` gives `trCfg d` applied to the original block's result.
3. **Trace bookkeeping (`trace_step`).** If the run is at a configuration with label `q` after `n` steps, then the automaton state after `n + 1` trace entries is `δ` applied to the state after `n` entries and `q`.
4. **Whole-run simulation (`run_tr`).** This is proved by induction on `n`. After `n` steps, the instrumented machine is in the image under `trCfg` of the original run's configuration after `n` steps, carrying the automaton state for the first `n` trace entries.
5. **Correct output (`halt_tr`, `update_haltList`).** The original machine halts in `haltList [y]`. The image of that configuration is `haltList` of the new machine with output `[acc(final state)]`. By the defining property of `g`, this output is `g a`.
6. **Polynomial space (`length_update_le`, `sum_trCfg_le`).** Each stack of an image configuration is at most one cell longer than the original stack. So the new machine uses at most `p(|a|) + |K|` cells, which puts `g` in PSPACE.
7. **Applying the hypothesis.** P = PSPACE then puts `g` in P.

## Why the hypothesis is needed

The trace can be exponentially long, and in general, properties of it are PSPACE-hard.

For example, take a polynomial-space evaluator for quantified Boolean formulas that jumps to a dedicated label just before it halts with "true". The automaton that checks "was this label ever visited" then decides TQBF. Any PSPACE machine can be modified in the same way. So Result, applied to the modified machines, puts every PSPACE problem in P. Proving Result unconditionally would therefore settle P versus PSPACE.

Steps 1 to 6 only build a polynomial-space machine. The hypothesis is the only step that turns an exponentially long computation into a polynomial-time one.

```lean
/-- The configuration of the finite TM2 machine `tm` after `n` steps on input `s`
(`none` once the machine has halted and is stepped again). -/
def runCfg (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (n : ℕ) :
    Option (Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :=
  (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm s))

/-- The list of program labels (instructions) executed during the first `n` steps on input `s`. -/
def labelTrace (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) : ℕ → List tm.Λ
  | 0 => []
  | n + 1 => labelTrace tm s n ++ ((runCfg tm s n).bind (fun c => c.l)).toList

/-- For every finite TM2 machine that halts on every input with a one-symbol output while using
polynomially many stack cells, and every finite automaton reading program labels, the predicate
"the automaton accepts the instruction trace of the run on `a`" is decidable in polynomial time. -/
def Result : Prop :=
  ∀ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    (∀ a : List Bool,
      (∃ b : Bool, Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
          (some [M.outputAlphabet.symm b]))) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        runCfg M.tm (a.map M.inputAlphabet.symm) n = some c →
          cfgSize M.tm c ≤ p.eval a.length) →
    ∀ (S : Type) [Fintype S] (δ : S → M.tm.Λ → S) (s₀ : S) (acc : S → Bool)
      (g : List Bool → Bool),
      (∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        runCfg M.tm (a.map M.inputAlphabet.symm) n = some c → c.l = none →
          g a = acc ((labelTrace M.tm (a.map M.inputAlphabet.symm) n).foldl δ s₀)) →
      InP g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English description agrees with the Lean `Result`. Both have the same assumptions: a finite TM2 machine that halts on every binary input with a one-symbol output, a polynomial bound on stack cells along the run, a finite automaton `(S, δ, s₀, acc)` over labels, and `g a` equal to `acc` of the folded label trace at the halting configuration. Both conclude `InP g`. One small point: "parity of running time" in the English means parity of the trace length. The trace records only steps whose label is `some`, which is every step before halting, so this is fine. The English doesn't claim anything beyond what the Lean states.
- **From the wild part: no.** The hypothesis is only applied directly at the end. Steps 1–6 show g ∈ PSPACE, and step 7 is just `Hypothesis g`. Showing g ∈ PSPACE is textbook: you simulate the machine and carry along a finite automaton state, which costs O(1) extra space. Polynomial-space machines are closed under running a finite-state monitor alongside, and that is folklore. So `Result` is just Hypothesis applied to a syntactically described subclass of PSPACE.
- **The writeup argues against itself.** Its own "Why the hypothesis is needed" section says Result implies P = PSPACE: a "label visited" monitor on a TQBF evaluator, or on any modified PSPACE machine, gives every PSPACE problem. Combined with the trivial PSPACE-membership half, this makes Result *equivalent* to the Hypothesis. That is a restatement, not a consequence. It contains no new information about what P = PSPACE would imply beyond "PSPACE problems are in P".
- **Novelty.** I didn't find this exact phrasing. The underlying facts are standard: PSPACE is closed under finite-state trace monitoring, and with P = PSPACE every PSPACE problem is in P. Model-checking regular or LTL properties of polynomial-space or succinct systems is a well-known PSPACE-complete setting. I've marked it KNOWN because it is a direct corollary of the definitions.
- **Verdict: not worth keeping.** It is the hypothesis restated with an automaton wrapper.
- **Search:** "finite automaton property of computation trace polynomial space machine PSPACE-complete P = PSPACE consequence". It found only the general background:
  - https://en.wikipedia.org/wiki/PSPACE-complete
  - https://www.Wikipedia.com/wiki/PSPACE
  - https://en.wikipedia.com/wiki/List_of_PSPACE-complete_problems
  - https://archive.model.in.tum.de/um/courses/complexity/SS11/slides/lecture8.pdf
