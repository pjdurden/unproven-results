# P = PSPACE lets you predict in polynomial time whether a polynomial-space machine halts after an even or odd number of steps

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [087-p-pspace-lets-you-predict-in-polynomial-time-whether-a-polyn-try2.lean](087-p-pspace-lets-you-predict-in-polynomial-time-whether-a-polyn-try2.lean)

## Result
Take any finite TM2 machine with binary input and output that halts on every input and uses polynomially many stack cells at every step. Its running time can be exponential in the input length. Under the hypothesis, some polynomial-time machine, given an input `a`, outputs `true` exactly when this machine halts on `a` after an odd number of steps. In other words, the parity of the running time of any polynomial-space computation can be computed in polynomial time.

## How it follows from the hypothesis
1. **Build a second machine** (`haltChain`, `liftStmt`, `parityTM`, `parityAux`). From the given machine M, build M′ whose internal state is `σ × Bool`. Each step first flips the extra bit and then runs M's instruction block unchanged. M's `halt` is replaced by one block that pops the output stack, pushes the encoded bit, resets the state to `(s₀, false)` and halts. Stacks, labels and alphabets stay the same.
2. **One block, simulated** (`stepAux_liftStmt`). Running a lifted block from state `(v, b)` gives the lifted image (`liftCfg`) of what M's block gives from `v`, and the bit is kept. The proof is by induction on the statement.
3. **Whole runs, simulated** (`parity_step`, `parity_bind`, `parity_iter`). After `n` steps, M′'s configuration is the lift of M's configuration after `n` steps, tagged with the bit `par n`, which is the parity of `n`.
4. **Correct halting** (`lift_halt`). Suppose M halts in the required final form, with output `[f a]` and every other stack empty. Then at the same moment M′ is in the required final form with output `[par N]`, where `N` is M's halting time.
5. **Space** (`sum_indicator_le`, `sum_len_lift`). Each lifted configuration has at most one more stack cell than the matching configuration of M. So M′ runs within space `p + 1`.
6. **Apply the hypothesis.** Steps 3 to 5 show that `g a := par (halting time of M on a)` is in PSPACE. The hypothesis then puts `g` in P.
7. **The halting time is unique** (`step_halted`, `iter_after_none`, `halt_unique`, `par_iff`). Once a halted configuration is reached, every later iterate is `none`. So any step `n` that gives a halted configuration equals M's halting time, and `g a = true ↔ Odd n`.

## Why the hypothesis is needed
A polynomial-space machine can run for exponentially many steps, so simulating it does not give the parity in polynomial time. Computing the parity is also as hard as anything in PSPACE. Take any polynomial-space decider and add one idle step before halting exactly when the answer is `true`. The parity of the running time then encodes the answer. So proving Result without the hypothesis would put every PSPACE problem in P, which is the open question itself. The hypothesis is applied to the specific PSPACE function built in steps 1 to 5, and that function exists only because of the simulation argument.

```lean
/-- `M` halts on every input `a` with output `[f a]`, and every configuration of its run
uses at most `p (|a|)` stack cells. -/
def PolySpaceRun (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (f : List Bool → Bool) : Prop :=
  ∀ a : List Bool,
    Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
      (some [M.outputAlphabet.symm (f a)])) ∧
    ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
      (flip bind (Turing.TM2.step M.tm.m))^[n]
          (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
        cfgSize M.tm c ≤ p.eval a.length

/-- For every polynomial-space halting machine there is a polynomial-time decider that tells,
on each input, whether the machine halts after an odd number of steps. -/
def Result : Prop :=
  ∀ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ) (f : List Bool → Bool),
    PolySpaceRun M p f →
      ∃ g : List Bool → Bool, InP g ∧
        ∀ (a : List Bool) (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
          (flip bind (Turing.TM2.step M.tm.m))^[n]
              (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
            c.l = none → (g a = true ↔ Odd n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says: for any polynomial-space machine M that halts with output `[f a]`, there is a `g` in P such that whenever M reaches a halted configuration (`c.l = none`) at step `n` on input `a`, `g a = true ↔ Odd n`. The English says "the parity of the running time of any polynomial-space computation can be computed in polynomial time." That is the same claim. The English hypotheses (finite TM2, binary input and output, halts on every input, polynomially many stack cells at every step) match `PolySpaceRun`. It claims nothing beyond Result.
- **FROM_WILD: NO.** Result is a special case of the hypothesis. All the real work goes into showing that one function, the parity of M's halting time, is in PSPACE. That is the clock-bit simulation (`parityTM`, `lift_halt`, space bound `p+1`). It is ordinary formalization and needs no assumption. The hypothesis "PSPACE ⊆ P" is then used exactly once, on that one function. This is the instantiation the rubric excludes. The proposer's own section "Why the hypothesis is needed" argues that Result is equivalent to P = PSPACE: add an idle step so the parity encodes any PSPACE answer. That makes Result a restatement of the hypothesis in disguise, not a new consequence. Nothing about generalized games, NP or the polynomial hierarchy is used. It only says that "a particular PSPACE function lands in P."
- **NOVELTY: KNOWN.** That P = PSPACE puts every PSPACE-computable predicate in P, including properties of a PSPACE machine's run such as halting-time parity, is folklore and holds by definition. The idle-step trick is the standard one used to make predicates like this PSPACE-hard. My search for "parity of running time" turned up nothing specific, only the standard facts about PSPACE-completeness and P versus PSPACE. No source treats this as a separate result, because it is immediate.
- **Verdict.** Not worth keeping. The Lean work (simulating TM2 with a parity bit, bounding the space) may be reusable as infrastructure, but the theorem is the hypothesis applied to one function.

Sources:
- [PSPACE (Wikipedia)](https://en.wikipedia.org/wiki/PSPACE)
- [PSPACE-complete (Wikipedia)](https://en.wikipedia.org/wiki/PSPACE-complete)
- [MIT 6.1400 lecture 22](https://people.csail.mit.edu/rrw/6.1400-2025/lec22-color.pdf)
- [BU CS332 lecture 25](https://cs-people.bu.edu/sofya/cs332/lecture-notes/CS332-Lec25.pdf)
