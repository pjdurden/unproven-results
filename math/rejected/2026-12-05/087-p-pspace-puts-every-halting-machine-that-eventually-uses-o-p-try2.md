# P = PSPACE puts every halting machine that eventually uses O(polynomial) space in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [087-p-pspace-puts-every-halting-machine-that-eventually-uses-o-p-try2.lean](087-p-pspace-puts-every-halting-machine-that-eventually-uses-o-p-try2.lean)

## Result
Let f be a Boolean function computed by a finite TM2 machine M that halts on every input with output [f a]. Suppose there are a polynomial p and constants K and N such that, on every input of length n ≥ N, every configuration on M's run uses at most K·p(n) stack cells. Inputs shorter than N have no space bound. Then f can be computed in polynomial time.

So P = PSPACE covers more than the strict class "space at most p(n) on every input". It also covers machines that are only known to use O(p(n)) space eventually. The constant does not have to be fixed in advance, and the finitely many short input lengths need no control.

## How it follows from the hypothesis
1. (`run_bounded`) A single halting run uses bounded space. If M produces output on input l, its run reaches the halt configuration at some step k. The next step gives `none`, because `TM2.step` returns `none` on a halted configuration. The run then stays at `none` forever (`Function.iterate_fixed`). So every configuration on the run appears at some step n ≤ k. Its size is at most the sum of the sizes at steps 0 through k (`Finset.single_le_sum`).
2. Because M halts on every input, step 1 gives a bound g(a) for each input a. We choose one for each a.
3. (`bound_short`) Any function g : List Bool → ℕ has a single upper bound D on all inputs of length at most N. The proof is by induction on N, with g generalized. A nonempty list splits into its first bit and its tail, and the induction hypothesis applies to t ↦ g(true :: t) and t ↦ g(false :: t).
4. Let q = C(K)·p + C(D). For inputs of length at least N, the size is at most K·p(n) ≤ q(n). For shorter inputs, the size is at most g(a) ≤ D ≤ q(n). So M together with q shows that f is in PSPACE, exactly as the frozen definition requires.
5. The hypothesis then gives InP f.
6. (`reverse`) Conversely, setting K = 1 and N = 0 turns the Result into the hypothesis, so the two statements are equivalent.

## Why the hypothesis is needed
The Result implies the hypothesis (theorem `reverse`, with K = 1 and N = 0). So a proof of the Result that does not use the hypothesis would prove P = PSPACE for Mathlib's TM2 model.

The Result is also not vacuous. The space condition only restricts inputs of length at least N, and it does not stop individual steps from increasing the configuration size. That was the flaw in the earlier non-growing-memory version: there, the empty input with output [b] already made the assumptions contradictory.

```lean
/-- If a finite TM2 machine halts on every input with the right output, and uses
`O(p(n))` stack cells on all inputs of length at least `N` (no bound on shorter inputs),
then the function it computes is in polynomial time. -/
def Result : Prop :=
  ∀ (f : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (K N : ℕ),
    (∀ a : List Bool,
      Nonempty (Turing.TM2Outputs M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]))) →
    (∀ a : List Bool, N ≤ a.length →
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ K * p.eval a.length) →
    InP f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. Both say: the machine halts on every input with output [f a]; for inputs of length at least N, every configuration on the run uses at most K·p(n) stack cells; shorter inputs have no bound; the conclusion is InP f. The English doesn't claim anything extra.
- **Not from the wild part.** The Result just restates the hypothesis with a different but equivalent definition of PSPACE. The proof itself says the two are equivalent: theorem `reverse`, with K = 1 and N = 0, turns the Result back into the hypothesis. The only extra work shows the class is unchanged by two things:
  - **Constant factors:** you can fold K into the polynomial (K·p).
  - **Finitely many short inputs:** a machine that halts uses bounded space on each run, so the finitely many inputs below length N share one bound D, which goes into the polynomial as a constant.

  Neither step needs anything about P vs PSPACE. The hypothesis is used once, as a black box, on a class that is the same as before, so the Result is the hypothesis in different words.
- **Already known.** It is standard folklore that complexity classes don't change under constant factors in the resource bound or under changes on finitely many inputs. Textbooks like Arora–Barak and Sipser state this robustness when they define PSPACE and the space classes. My search found no paper on this exact statement, but the content is textbook-level. The only new thing is that it's formalised for Mathlib's TM2 model. That is a useful sanity check that the frozen definition isn't too narrow (and the earlier version had vacuous assumptions), but it isn't a result worth keeping on its own.
- **Verdict:** don't keep it. At best it's a lemma showing the definition is robust.
- **Search:** "PSPACE closed under finite variations constant factor space bound definition robust O(p(n)) eventually" found no direct statement. The closest hit was the remark in [Space hierarchy theorem](https://www.Wikipedia.com/wiki/Space_hierarchy_theorem) that standard space classes are defined up to a constant factor. Others seen: [PSPACE complete](https://www.wikipedia.com/wiki/PSPACE_complete), [arXiv 2610.40025](https://arxiv.org/pdf/2610.40025) (its "eventually robust" means something else), [arXiv 2010.02823](https://arxiv.org/abs/2010.02823v3) and [LMCS 6832](https://lmcs.episciences.org/6832/pdf) (not relevant).
