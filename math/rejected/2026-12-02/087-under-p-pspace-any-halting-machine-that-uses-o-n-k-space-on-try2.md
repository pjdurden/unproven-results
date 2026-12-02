# Under P = PSPACE, any halting machine that uses O(n^k) space on all long inputs decides a problem in P

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [087-under-p-pspace-any-halting-machine-that-uses-o-n-k-space-on-try2.lean](087-under-p-pspace-any-halting-machine-that-uses-o-n-k-space-on-try2.lean)

## Result
Let f be a decision problem on binary strings. Suppose some finite multi-stack Turing machine (Mathlib's TM2 model) halts on every input with output f(a). Suppose also that there are constants C, k and N such that, on every input of length n ≥ N, each configuration of the run has at most C·n^k stack cells. So the space is O(n^k) in the usual asymptotic sense. Short inputs carry no space bound, and the running time is not bounded at all. Then a TM2 machine decides f in polynomial time.

## How it follows from the hypothesis
1. `iter_succ_apply`, `iter_add` and `iter_none` are basic facts about iterating a partial step function. One extra step is one more application of the step. Iteration counts add. Iterating from `none` stays at `none`.
2. `run_le_steps`: suppose the run reaches the halting configuration at step s. A TM2 machine cannot step out of a halting configuration, so every later iterate is `none`. So every configuration the run actually reaches appears at some step n ≤ s.
3. `exists_space_bound`: each input has a halting run of some length s. The largest configuration size over steps 0..s bounds the space on that input. This is a finite maximum, taken with `Finset.sup`.
4. `bdd_on_length` and `bdd_on_short`: for any function B on binary strings, one constant D bounds B on all strings shorter than N. The proof is by induction on the length, splitting on the first bit, so there are only finitely many strings to cover.
5. `main`: step 4 combines the per-input bounds from step 3 into one constant D. Then on every input, every reached configuration has size at most C·n^k + D. This is the value at n of the polynomial C·X^k + D. So f meets the frozen `InPSPACE` definition, and the hypothesis turns this into `InP f`.

## Why the hypothesis is needed
The conclusion is membership in P. The machines allowed in the premise include all polynomial-space deciders, and these may run for exponentially many steps. Without P = PSPACE, nothing turns such a machine into a polynomial-time one. Taking N = 0 and suitable C and k in Result gives back the full claim PSPACE ⊆ P. So Result cannot be proved from Mathlib alone unless P versus PSPACE is settled. What Result adds to the hypothesis is robustness: the space bound only has to hold asymptotically. The finite-run argument in steps 2 to 4 handles small inputs and constant factors. Result is therefore equivalent to the hypothesis.

```lean
/-- The configuration of the machine of `M` after `n` steps on input `a`
(`none` once the machine has halted). -/
def runCfg (M : Turing.TM2ComputableAux Bool Bool) (a : List Bool) (n : ℕ) :
    Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  (flip bind (Turing.TM2.step M.tm.m))^[n]
    (some (Turing.initList M.tm (a.map M.inputAlphabet.symm)))

/-- Every problem decided by a halting TM2 machine whose space is `O(n^k)` asymptotically
(at most `C * n^k` cells on every input of length `n ≥ N`, nothing required on shorter
inputs, no time bound at all) is decided in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool) (C k N : ℕ),
    (∀ a : List Bool, Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    (∀ a : List Bool, N ≤ a.length →
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        runCfg M a n = some c → cfgSize M.tm c ≤ C * a.length ^ k) →
    InP f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English section titled "Result" says what the Lean `Result` says: a halting TM2 decider, the space bound C·n^k for n ≥ N, nothing required on short inputs, no time bound, and the conclusion `InP f`. The section "Why the hypothesis is needed" also claims Result is equivalent to the hypothesis. That is commentary, not part of Result. It is true anyway: take N = 0 and a bound C·n^k at or above the polynomial p.
- **Not from the wild part. Result is a restatement of the hypothesis.** Standard textbooks define PSPACE as the union over k of SPACE(n^k), with an O(·) bound that holds for all large n. Lean's `InPSPACE` uses an exact bound p(|a|) on every input. Result just shows that the asymptotic version of the definition is the same as the exact one. The argument (finitely many short inputs, each with a finite halting run, so take a max D and use the polynomial C·X^k + D) is bookkeeping that matches the two definitions. It uses nothing specific to P = PSPACE: the same padding would carry over to any hypothesis of the form "PSPACE ⊆ X". The hypothesis is used once, directly, as an instance. The document itself says Result is "equivalent to the hypothesis", which means it adds nothing beyond the definition being robust. Not worth keeping.
- **Novelty.** It is known that O(n^k) space and polynomial space define the same class. This is just the textbook definition of PSPACE, so there is nothing new here.
- **Search:** "PSPACE definition O(n^k) space union SPACE(n^k) P = PSPACE open problem". Sources: [Wikipedia PSPACE](https://www.Wikipedia.com/wiki/PSPACE), [UWaterloo CS365 Space Complexity](https://cs.uwaterloo.ca/~eblais/cs365/w25/space), [Encyclopedia of Math PSPACE](https://encyclopediaofmath.org/wiki/PSPACE), [UMD lecture 21 space](https://www.cs.umd.edu/class/spring2026/cmsc452/slides/lecture21-space.pdf), [Oxford CC slides 6](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/2018-19/slides6.pdf).
