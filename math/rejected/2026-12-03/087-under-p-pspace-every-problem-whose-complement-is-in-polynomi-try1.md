# Under P = PSPACE, every problem whose complement is in polynomial space is in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [087-under-p-pspace-every-problem-whose-complement-is-in-polynomi-try1.lean](087-under-p-pspace-every-problem-whose-complement-is-in-polynomi-try1.lean)

## Result
Assume P = PSPACE. Let f be a yes/no problem on binary strings, and suppose its complement (the problem a ↦ not f(a)) is decided by a finite TM2 machine in polynomial space. Then f itself is decided in polynomial time. Put another way, coPSPACE ⊆ P. The converse also holds: this statement implies the hypothesis, so the two are equivalent.

## How it follows from the hypothesis
1. Define `flipBit : Bool ≃ Bool`, the bit flip, as an equivalence.
2. Polynomial space is closed under complement, and the machine does not change (`inPSPACE_neg`). Take a machine M that decides f in polynomial space and keep its transition function, its input alphabet and its stacks. Change only how its output symbol is read: compose its output-alphabet equivalence with `flipBit`. The relabelled machine reaches exactly the same configurations, so the same polynomial still bounds its space. Its encoded final answer for `!f a` is `M.outputAlphabet.symm (!!f a) = M.outputAlphabet.symm (f a)`, which is what M already outputs. So the relabelled machine decides `!f` in polynomial space. The lemma is stated for any g with g a = !f a.
3. Main direction. We are given that `fun a => !f a` is in PSPACE. Apply step 2 to that problem; the double negation cancels by `Bool.not_not`, so f is in PSPACE.
4. Apply the hypothesis to step 3 to get that f is in P.
5. Converse. Let f be in PSPACE. Step 2 puts `fun a => !f a` in PSPACE, and the Result then puts f in P. That is exactly the hypothesis.

## Why the hypothesis is needed
In general the Result concludes that a problem is in polynomial time. The only information it has is a polynomial-space machine for the problem's complement. Step 2 shows that "complement in PSPACE" is the same as "in PSPACE", so proving the Result without the hypothesis would prove PSPACE ⊆ P, which is open. The `reverse` theorem makes this exact: the Result is equivalent to the hypothesis.

```lean
/-- coPSPACE ⊆ P: any decision problem whose complement is decidable in polynomial space
is decidable in polynomial time. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE (fun a => !f a) → InP f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. This Result is the hypothesis said a different way.

- **Match:** The English matches the Lean Result: "∀ f, InPSPACE (¬f) → InP f", i.e. coPSPACE ⊆ P under P = PSPACE. The extra claim that the two are equivalent is also accurate.
- **Why it doesn't rest on the wild part:** The proof's own step 2 shows PSPACE is closed under complement. It does this by swapping the output bit, and the machine and its space bound stay the same. That makes "complement in PSPACE" the same as "in PSPACE", so the Result reduces to PSPACE ⊆ P, which is the hypothesis itself. The proof applies the hypothesis once to one problem, after one change of variables, and the authors' `reverse` theorem proves the two statements are equivalent. A Result that is provably equivalent to the hypothesis using only known facts is a reformulation, not a consequence. Nothing new is learned about what P = PSPACE implies.
- **Known:** PSPACE = coPSPACE is a standard, easy fact. So "P = PSPACE ⇒ coPSPACE ⊆ P" is known. Wikipedia lists complementation among PSPACE's closure properties. Cornell's CS6810 lecture notes and arXiv:1609.09562 both call PSPACE = coPSPACE well known.
- **Search:** "PSPACE closed under complement coPSPACE = PSPACE".

Sources:
- [Wikipedia: PSPACE](https://www.Wikipedia.com/wiki/PSPACE)
- [Cornell CS6810 lecture 8](https://courses.cs.cornell.edu/cs6810/2023fa/lec8.pdf)
- [arXiv:1609.09562, NP vs PSPACE](https://arxiv.org/pdf/1609.09562)
- [WikiMili: PSPACE](https://wikimili.com/en/PSPACE)
