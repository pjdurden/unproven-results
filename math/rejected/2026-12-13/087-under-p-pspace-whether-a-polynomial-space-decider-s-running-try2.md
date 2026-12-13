# Under P = PSPACE, whether a polynomial-space decider's running time is odd can be decided in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [087-under-p-pspace-whether-a-polynomial-space-decider-s-running-try2.lean](087-under-p-pspace-whether-a-polynomial-space-decider-s-running-try2.lean)

## Result
Assume the hypothesis. Let M be any finite TM2 machine that decides a Boolean function in polynomial space. This means that on every input M halts with a one-symbol output, and every configuration it reaches uses polynomially many stack cells. Then the question "is the number of steps M takes on input a odd?" can be decided in polynomial time.

The running time of such a machine can be exponential in the input length. A binary counter that counts through all strings of length |a| is one example. So the Result says that one bit of information about an exponentially long computation can be read off in polynomial time.

## How it follows from the hypothesis
1. **The running time is well defined** (`after_halt`, `halt_step_none`, `haltsAt_unique`, `runTime_eq`). Once a run reaches a configuration with no label, every later step gives `none`. So the halting step is unique, and `runTime` returns exactly the step count T recorded in M's `TM2Outputs` witness.
2. **A machine that tracks parity** (`trStmt`, `parityTM`). It has the same stacks as M. Its labels are `Option Λ` and its internal state is `σ × Bool`. Each original label first flips the Boolean and then runs the translated instruction. Every `halt` is redirected to an extra label `none`. That label pops the output symbol, pushes the encoding of the parity bit, resets the state, and halts.
3. **Step-by-step simulation** (`stepAux_tr`, `step_lift`, `iter_lift`). The translation commutes with `stepAux`. By induction on n, the new machine after n steps is in M's n-th configuration, with its label wrapped in `some` and parity bit `isOdd n`.
4. **Correct output** (`halt_stk_swap`, `post_step`). After T steps the new machine is at the cleanup label holding M's final stacks. One more step reaches `haltList [isOdd T]`, so it outputs `[isOdd (runTime …)]` in T + 1 steps.
5. **Polynomial space** (`cfgSize_lift`, `cfgSize_halt`, `parity_pspace`). For n ≤ T, each configuration has exactly the stacks of M's n-th configuration. At step T + 1 it uses as much space as M's final configuration. Every later step gives `none`. So M's polynomial bound p carries over, and the parity function is in `InPSPACE`.
6. **Apply the hypothesis** (`main`). It turns the `InPSPACE` witness into `InP`.

## Why the hypothesis is needed
The running time T can be exponential, so neither M nor the parity machine runs in polynomial time. No unconditional argument is known for computing T mod 2 faster than running the machine.

The Result also implies P = PSPACE. Take any polynomial-space decider for a function g. Make it track the parity of its own step count. At the end, have it take zero or one extra steps so that the total parity equals g(a). The Result then puts g in P. So the Result cannot be proved without settling P versus PSPACE. This converse argument is not formalised below.

```lean
open Turing

/-- The run of `tm` on input `s` is in a halted configuration (no current label) after
exactly `n` steps. -/
def HaltsAt (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (n : ℕ) : Prop :=
  ∃ c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
    (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm s)) = some c ∧
      c.l = none

open Classical in
/-- The running time of `tm` on input `s`: the step at which it halts (0 if it never halts). -/
def runTime (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) : ℕ :=
  if h : ∃ n, HaltsAt tm s n then Classical.choose h else 0

/-- `isOdd n` is `true` exactly when `n` is odd. -/
def isOdd : ℕ → Bool
  | 0 => false
  | n + 1 => !isOdd n

/-- For every polynomial-space TM2 decider `M`, the parity of its running time is
decidable in polynomial time. -/
def Result : Prop :=
  ∀ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ) (f : List Bool → Bool),
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)])) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length) →
    InP (fun a => isOdd (runTime M.tm (a.map M.inputAlphabet.symm)))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English summary says the same thing as `Result`. If M is a TM2 decider that halts on every input with output `[f a]` and stays within polynomial space, then the function a ↦ isOdd(runTime M a) is in `InP`. The summary's later section says the Result also implies P = PSPACE, but it labels that "not formalised", so it isn't counted as part of the claim. The claim that `runTime` equals the true step count only works because the hypothesis guarantees M halts, and the summary states that.
- **FROM_WILD: NO.** The hypothesis is only applied to one specific function. Tracking the parity of the step count in a finite control bit, while keeping the same stacks, is a standard construction. It shows directly that "parity of the running time of a PSPACE decider" is in PSPACE. After that, the proof applies `Hypothesis` once to that function to get `InP`. The deep part, P = PSPACE, is never used beyond the textbook fact "PSPACE ⊆ P, so this PSPACE function is in P". The Result is a special case of the hypothesis. All the real work in the proof (the parity-tracking machine, the step-by-step simulation, the space bound carrying over) is modelling bookkeeping inside Mathlib's TM2 framework. None of it uses the wild hypothesis.
- **Converse.** The summary notes that the Result implies P = PSPACE. That makes the Result essentially *equivalent* to the hypothesis, which reinforces the verdict: it restates the hypothesis rather than drawing a new consequence from it.
- **NOVELTY: KNOWN.** I found no paper that states this exact sentence. It is still folklore: under P = PSPACE, every PSPACE-computable predicate is in P, and the parity of a halting machine's step count is trivially PSPACE-computable with a one-bit counter. A related fact is the [FSS84] "PARITY ∈ PSPACE^O" lemma, which uses the same parity-bit trick.
- **Search.** One standard query: "P = PSPACE implies parity of running time of polynomial space machine computable in polynomial time". It found nothing that addresses this specific statement. The relevant hits were about PSPACE-parity arguments and the P vs PSPACE background:
  - https://arxiv.org/pdf/2502.09279 (Oracle Separations for RPH; parity in PSPACE^O lemma)
  - https://arxiv.org/pdf/1411.0628
  - https://arxiv.org/pdf/2502.17779
  - https://en.wikipedia.org/wiki/PSPACE
- **Verdict.** Not worth keeping as a consequence of the wild hypothesis. It is a formalisation exercise: a correct Mathlib TM2 parity-tracking simulation, followed by instantiating the hypothesis once.
