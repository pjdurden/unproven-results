# Under P = PSPACE, a polynomial-space problem, its complement and its bit-flipped version are all in P

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [087-under-p-pspace-a-polynomial-space-problem-its-complement-and-try2.lean](087-under-p-pspace-a-polynomial-space-problem-its-complement-and-try2.lean)

## Result
Take any decision problem f on binary strings that some finite TM2 machine decides in polynomial space. Then each of these four problems is decided by a finite TM2 machine in polynomial time:
- f itself,
- its complement, a ↦ ¬f(a),
- its input-negated version, a ↦ f(ā), where ā flips every bit of a,
- the complement of the input-negated version, a ↦ ¬f(ā).

## How it follows from the hypothesis
1. **Flipping the output keeps a problem in PSPACE (`compl_pspace`).** Take a polynomial-space machine M for f. Keep the same machine, but read its output alphabet through Boolean negation: compose `M.outputAlphabet` with the negation equivalence `notEquiv`. The new machine has the same runs, so it uses the same space bound. The symbol it writes is now read as ¬f(a).
2. **Flipping the input keeps a problem in PSPACE (`flip_pspace`).** Keep the same machine again, but compose `M.inputAlphabet` with `notEquiv`. Encoding a under this new alphabet gives exactly the stack that M gets when it runs on ā (by `List.map_map`). So the run on a is M's run on ā, and its output is read as f(ā). Since ā has the same length as a (`List.length_map`), the space bound p(|a|) still holds.
3. **Combining the two.** Applying step 2 and then step 1 puts a ↦ ¬f(ā) in PSPACE.
4. **Using the hypothesis.** P = PSPACE is applied four separate times, once each to f, to its complement, to its input-negated version, and to the complement of that. Each application gives a polynomial-time machine.

## Why the hypothesis is needed
Steps 1 to 3 only show that the four problems are in PSPACE. Nothing about them gives a polynomial time bound, because a polynomial-space machine can run for exponentially many steps. The only thing that turns each space bound into a time bound is the claim that PSPACE is contained in P. Without it, all four conclusions would be statements of the form "this PSPACE problem is in P", which is exactly the open question.

```lean
/-- Boolean negation as a self-equivalence of `Bool`. -/
def notEquiv : Bool ≃ Bool := ⟨not, not, fun b => Bool.not_not b, fun b => Bool.not_not b⟩

def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f →
    InP f ∧ InP (fun a => !f a) ∧ InP (fun a => f (a.map not)) ∧
      InP (fun a => !f (a.map not))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Match: the Result says the same thing as the English "## Result" section: four conjuncts (f, ¬f, f∘flip, ¬f∘flip), each in P, for every f in PSPACE. The one-line headline leaves out the fourth conjunct (complement of the flipped version), so it says less than the Result, not more. That counts as a match.

From the wild part: NO. The Result is just the Hypothesis applied four times. Each application is to f after a trivial change: the same machine with its input or output alphabet relabelled by `notEquiv`. The only real work is showing that PSPACE is closed under complement and under flipping input bits, which is standard. The space-to-time step that makes P = PSPACE a wild claim goes in unchanged. Its first conjunct, InP f, is the Hypothesis itself, and the other three are special cases of it. Nothing new depends on P = PSPACE beyond instantiating it, so this is decorative use.

Novelty: KNOWN. That PSPACE = coPSPACE and that P is closed under complement are textbook facts. From these, P = PSPACE ⟹ coPSPACE = P is a well-known one-line consequence. The NP version (NP = PSPACE ⟹ NP = coNP via PSPACE = coPSPACE) is also stated in the literature. Closure under relabelling input bits is folklore and is too trivial to appear in print as a result. Search: "PSPACE closed under complement P = PSPACE implies co-PSPACE in P".

Sources:
- [PSPACE (Wikipedia)](https://en.wikipedia.org/wiki/PSPACE)
- [P (complexity) (Wikipedia)](https://en.wikipedia.org/wiki/P_(complexity))
- [NP vs PSPACE (arXiv:1609.09562)](https://arxiv.org/pdf/1609.09562)
- [Edinburgh ITCS lecture 13](https://www.inf.ed.ac.uk/teaching/courses/itcs/lec13.pdf)

Verdict: not worth keeping.
