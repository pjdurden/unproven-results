# P = PSPACE implies every PSPACE problem is decided in time polynomial in its starting work space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [087-p-pspace-implies-every-pspace-problem-is-decided-in-time-pol-try2.lean](087-p-pspace-implies-every-pspace-problem-is-decided-in-time-pol-try2.lean)

## Result
Assume P = PSPACE. Take any decision problem f on binary strings that is in PSPACE. Then there is a finite Mathlib TM2 machine M and a polynomial q such that, on every input a, M halts with output `[f a]` within q(S) steps. Here S is the total work space of M's starting configuration, meaning the summed lengths of all its stacks. So no PSPACE problem needs a decider whose running time is super-polynomial in the work space it starts with. Without the hypothesis, a machine that uses polynomial space can still run for a number of steps exponential in that space.

## How it follows from the hypothesis
1. Let f be in PSPACE. By the hypothesis, f is in P. So there is a `TM2ComputableInPolyTime` machine M with a time polynomial q, and on every input a, M outputs `[f a]` within q(|a|) steps.
2. Lemma `cfgSize_initList`: the starting configuration `initList tm s` puts `s` on the input stack k₀ and leaves every other stack empty, so its total stack size is exactly `s.length`. The proof splits the sum over the stacks with `Finset.sum_eq_single k₀`. It uses the machine's own finiteness witness `tm.kFin` for the stack index type.
3. For the encoded input `a.map M.inputAlphabet.symm`, step 2 and `List.length_map` show that the starting work space S equals |a|.
4. So the bound q(|a|) from step 1 is the same as q(S), which is the Result. The witnesses are M's underlying `TM2ComputableAux` and q.

## Why the hypothesis is needed
Step 1 is the only place a polynomial time bound comes from. It turns a machine that is only known to halt using polynomial space into one that halts in polynomial time. Steps 2 to 4 hold without the hypothesis. They only turn "polynomial in the input length" into "polynomial in the starting work space". Without P = PSPACE, the only known deciders for a PSPACE problem may run for a number of steps exponential in their space, and no known theorem gives such a problem a decider whose running time is polynomial in its starting space. The hypothesis is used as a black box, and given step 3 the Result is close to a restatement of P = PSPACE in terms of space.

```lean
/-- Every PSPACE problem has a TM2 decider whose running time on input `a` is bounded by a
polynomial in the total stack size of its starting configuration. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
      ∀ a : List Bool,
        Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
          (some [M.outputAlphabet.symm (f a)])
          (q.eval (cfgSize M.tm (Turing.initList M.tm (a.map M.inputAlphabet.symm)))))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is a restatement of P = PSPACE, not a consequence of it. The proof uses the hypothesis directly to get a polynomial-time TM2 decider, which takes q(|a|) steps. The rest of the proof only shows that the starting configuration's total stack size equals |a|, since only the input stack is non-empty. So q(S) is the same as q(|a|), and the Result just says "f ∈ P" in slightly different notation. The converse holds just as easily: the Result's machine M decides f in time q(|a|), which gives a `TM2ComputableInPolyTime` witness. So Result ⇔ Hypothesis, and it adds no mathematical content. The English text matches the Lean statement. The sentence "Without the hypothesis, a machine that uses polynomial space can still run for a number of steps exponential in that space" is a remark about specific machines, not part of the claim. It does not overstate the Result. The Result is known in the sense that it is just the definition of P = PSPACE written in terms of space. A web search found only the standard material on P vs PSPACE and nothing that treats this as a separate result. Verdict: not worth keeping.

Sources:
- [P vs. PSPACE (Open Problem Garden)](https://garden.irmacs.sfu.ca/op/p_vs_pspace)
- [PSPACE-complete (Wikipedia)](https://en.wikipedia.org/wiki/PSPACE-complete)
- [Every polynomial-time 1-degree collapses iff P = PSPACE (JSL)](https://resolve.cambridge.org/core/journals/journal-of-symbolic-logic/article/every-polynomialtime-1degree-collapses-if-and-only-if-p-pspace/2762FB5600F612AE450FF1715D3EDCD8)
