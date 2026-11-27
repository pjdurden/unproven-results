# Under P = PSPACE, the complement of every PSPACE problem is decidable in polynomial time

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [087-under-p-pspace-the-complement-of-every-pspace-problem-is-dec-try1.lean](087-under-p-pspace-the-complement-of-every-pspace-problem-is-dec-try1.lean)

## Result
Assume P = PSPACE. Let f be a decision problem on binary strings that some finite Mathlib TM2 machine decides in polynomial space. Then some finite TM2 machine decides the complement a ↦ ¬f(a) in polynomial time.

The Lean file also proves the converse (Result implies Hypothesis), so the Result is equivalent to the hypothesis. It is close to a rephrasing of P = PSPACE: it says PSPACE is contained in co-P. This is the main weakness of the result. It was chosen because Mathlib can prove every step without building any Turing machine by hand.

## How it follows from the hypothesis
1. `notEquiv` is Boolean negation written as a self-equivalence of `Bool`. `not_not'` says that negating twice gives back the original value.
2. `flipOut` starts from a polynomial-time TM2 decider for f. It keeps the same machine, input encoding and time polynomial, and changes only the output decoding: `outputAlphabet` becomes `outputAlphabet.trans notEquiv`. The machine still writes the same symbol, but that symbol now reads as ¬f(a). So `inP_not` shows that P is closed under complement. The only fact needed is that the new decoding of ¬f(a) unfolds to the old decoding of ¬¬f(a), which equals f(a).
3. `main`: if f is in PSPACE, the hypothesis puts f in P, and step 2 then puts ¬f in P.
4. `reverse` (the converse): `inPSPACE_not` applies the same relabeling to the space-bounded machine. The run does not change, so the space bound still holds and ¬f is in PSPACE. Applying the Result to ¬f puts ¬¬f = f in P, which gives back the hypothesis.

## Why the hypothesis is needed
Relabeling the output is cheap, but it never changes how long the machine runs. A space-bounded machine can run for exponentially many steps. Relabeling turns a PSPACE decider for f into a PSPACE decider for ¬f, but membership in P needs a polynomial time bound, and only the hypothesis provides it. Step 4 shows the Result is equivalent to the hypothesis, so proving it outright would settle P = PSPACE.

```lean
/-- Every problem decidable in polynomial space has a complement decidable in polynomial time. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP (fun a => !f a)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English text says what Result says: if P = PSPACE, the complement of every PSPACE problem is in P. The write-up itself admits that the Result is equivalent to the hypothesis.
- **From the wild part:** The Result is only a restatement of P = PSPACE. It says PSPACE ⊆ coP. P is closed under complement because you can relabel the output (the `flipOut` construction), so coP = P. That makes PSPACE ⊆ coP the same statement as PSPACE ⊆ P. The Lean proof uses the hypothesis once, plugged straight in, and then adds a textbook closure fact. The authors also prove the converse direction, which confirms there's no new content. Not worth keeping.
- **Novelty:** Textbook material. Deterministic time classes are closed under complement (you swap the accept and reject states), and so is PSPACE. I searched for "P closed under complement PSPACE closed under complement P = PSPACE iff PSPACE ⊆ coP". No source states the exact equivalence. It follows in one line from the standard closure facts, which these sources state:
  - [Complement (complexity), Wikipedia](https://en.wikipedia.org/wiki/Complement_(complexity))
  - [PSPACE, Wikipedia](https://www.Wikipedia.com/wiki/PSPACE)
  - [Edinburgh ITCS lecture 13](https://www.inf.ed.ac.uk/teaching/courses/itcs/lec13.pdf)
  - [UVA Theory Lectures 17–20](https://www.cs.virginia.edu/~robins/cs6160/slides/Theory_Lecture_17-20.pdf)
  - [UW space complexity handout](https://courses.cs.washington.edu/courses/csep531/09wi/handouts/space-complexity.pdf)
