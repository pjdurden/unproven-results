# P = PSPACE puts every co-PSPACE problem in P

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [087-p-pspace-puts-every-co-pspace-problem-in-p-try1.lean](087-p-pspace-puts-every-co-pspace-problem-in-p-try1.lean)

## Result

Assume P = PSPACE, formalized with Mathlib's finite multi-stack Turing machines. Then every binary decision problem whose complement can be decided in polynomial space can also be decided in polynomial time. Put shortly, coPSPACE ⊆ P.

## How it follows from the hypothesis

1. **PSPACE is closed under complement in this model, with no new machine.** Take a polynomial-space machine `M` for `f`. Keep its program and input alphabet. Change only the identification of the output alphabet with `Bool` by composing it with Boolean negation (`flipB`). The run on every input is unchanged, so the halting behaviour and the polynomial space bound stay the same. The output stack, which used to be read as `f a`, is now read as `!f a`. So `fun a => !f a` is in PSPACE (lemma `inPSPACE_compl`).
2. Suppose the complement `fun a => !g a` is in PSPACE. By step 1 its complement `fun a => !!g a` is also in PSPACE.
3. Pointwise, `!!g a = g a`, so that function equals `g`. Therefore `g` is in PSPACE.
4. Apply the hypothesis PSPACE ⊆ P to `g`. So `g` is in P.

## Why the hypothesis is needed

Without the hypothesis, the Result is false only if P ≠ PSPACE, but proving it outright is at least as hard as proving PSPACE ⊆ P, which is an open problem. The theorem `reverse` shows why: the Result implies the Hypothesis. Given any PSPACE problem `f`, step 1 shows its complement is in PSPACE, and the Result then puts `f` in P. So the Result is equivalent to PSPACE ⊆ P, and any outright proof of it would prove PSPACE ⊆ P.

```lean
/-- Every decision problem whose complement is decidable in polynomial space is decidable
in polynomial time (coPSPACE is contained in P). -/
def Result : Prop :=
  ∀ g : List Bool → Bool, InPSPACE (fun a => !g a) → InP g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim, "P = PSPACE puts every co-PSPACE problem in P", says what Result says (coPSPACE ⊆ P) and nothing more. Result does need the hypothesis, but only as a restatement. PSPACE = coPSPACE is a textbook fact, and in this model it takes nothing more than relabelling the output alphabet. So coPSPACE ⊆ P is just PSPACE ⊆ P with a double negation `!!g = g` inserted. The writeup admits this itself: its theorem `reverse` shows Result ⇔ Hypothesis. That makes Result an equivalent reformulation of the hypothesis, not a consequence of it. Nothing about the wild content (perfect play being easy, the hierarchy collapsing) is used. Only one inclusion is applied, once, to a function that is in PSPACE trivially. Not worth keeping.

Search: "PSPACE closed under complement PSPACE = coPSPACE". The closure is standard textbook material: Wikipedia states co-PSPACE = PSPACE, Cornell's CS6810 notes give the closure, Princeton's COS487 assigns it as an exercise, and an arXiv survey calls it "well-known (and not hard to prove)".

Sources:
- [Wikipedia: PSPACE](https://www.Wikipedia.com/wiki/PSPACE)
- [Cornell CS6810 lecture 8](https://courses.cs.cornell.edu/cs6810/2023fa/lec8.pdf)
- [Princeton COS487 assignment](https://www.cs.princeton.edu/courses/archive/fall06/cos487/asst8.pdf)
- [On proof theory in computer science (arXiv)](https://arxiv.org/pdf/2012.04437)
