# If P = PSPACE, the complement of every PSPACE problem is decidable in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [087-if-p-pspace-the-complement-of-every-pspace-problem-is-decida-try1.lean](087-if-p-pspace-the-complement-of-every-pspace-problem-is-decida-try1.lean)

## Result
Assume P = PSPACE. Let f be any decision problem on binary strings that some finite Mathlib TM2 machine decides within polynomial work space. Then some finite TM2 machine decides its complement `a ↦ ¬ f(a)` within polynomial time. In complexity terms, coPSPACE ⊆ P.

## How it follows from the hypothesis
1. **In this model, PSPACE is closed under complement.** Take a polynomial-space witness `(M, p)` for f. Keep the same machine and the same input encoding, and form `negAux M`. Its output alphabet equivalence is `M.outputAlphabet` followed by Boolean negation (`boolNotEquiv`). The machine writes the symbol `outputAlphabet.symm (f a)`. Because `¬¬b = b`, that symbol equals `(outputAlphabet.trans not).symm (¬ f a)`, so the new decoder reads it as `¬ f(a)`. The machine itself does not change, so its reachable configurations are the same and the bound `p` still holds. This is the lemma `inPSPACE_not`.
2. **Apply the hypothesis.** P = PSPACE turns this polynomial-space witness for `¬ f` into a polynomial-time TM2 machine for `¬ f`. This is `main`.
3. **Converse.** Assume every PSPACE complement is in P, and take f in PSPACE. By step 1, `¬ f` is in PSPACE, so `¬¬ f` is in P. Since `¬¬ f = f` at every input, f is in P. This is `reverse`.

## Why the hypothesis is needed
`reverse` shows that Result implies Hypothesis. A proof of Result without the hypothesis would therefore prove P = PSPACE, which is an open problem. The wild claim carries the whole argument. The only other fact used is the observation in step 1: in this model, flipping the answer costs no extra space.

```lean
/-- The complement of every polynomial-space decision problem is decidable in polynomial time
(coPSPACE ⊆ P). -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP (fun a => !f a)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English statement matches Result: assume P = PSPACE, then coPSPACE ⊆ P. Result needs the hypothesis, but only as a restatement of it. The submission's own `reverse` lemma proves Result → Hypothesis, so Result is equivalent to P = PSPACE. The only step in between is that PSPACE is closed under complement, and in this TM2 model that is just relabelling the output alphabet with Boolean negation. That closure fact is textbook (coPSPACE = PSPACE), so "coPSPACE ⊆ P" is "PSPACE ⊆ P" with a trivial rewrite. Nothing new follows from the wild assumption, and it is not worth keeping. I searched "PSPACE closed under complement coPSPACE = PSPACE". Wikipedia states coPSPACE = PSPACE directly, and course notes and an arXiv survey call it well known and easy.

Sources:
- [Wikipedia: PSPACE](https://en.wikipedia.org/wiki/PSPACE)
- [Cornell CS 6810 lecture 8](https://courses.cs.cornell.edu/cs6810/2023fa/lec8.pdf)
- [arXiv 2012.04437, On proof theory in computer science](https://arxiv.org/pdf/2012.04437)
