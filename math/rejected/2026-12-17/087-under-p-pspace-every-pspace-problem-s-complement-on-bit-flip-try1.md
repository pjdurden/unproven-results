# Under P = PSPACE, every PSPACE problem's complement on bit-flipped inputs is in P

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [087-under-p-pspace-every-pspace-problem-s-complement-on-bit-flip-try1.lean](087-under-p-pspace-every-pspace-problem-s-complement-on-bit-flip-try1.lean)

## Result
Let f be any decision problem on binary strings that some finite multi-stack Turing machine decides in polynomial space. Define g(a) = not f(ā), where ā is a with every bit flipped. Then some Turing machine decides g in polynomial time. Together, complementing and bit-flipping turn PSPACE problems into polynomial-time problems.

## How it follows from the hypothesis
1. PSPACE is closed under this transformation, and the machine does not change. Start from a polynomial-space machine M for f. Build M' with the same transition table, but compose both its input alphabet map and its output alphabet map with Boolean negation (`flipEquiv`).
2. Input side. Feeding a to M' puts exactly the stack contents on the input stack that feeding ā to M would (`hin`, from `List.map_map`). So M' runs the same computation on a that M runs on ā.
3. Output side. M halts with the symbol encoding f(ā). M' decodes that symbol through the negated alphabet, so it outputs not f(ā) = g(a) (`hout`, from `Bool.not_not`).
4. Space bound. Both runs pass through the same configurations, and ā has the same length as a. So the bound p(|ā|) on M becomes p(|a|) for M' (`List.length_map`). Hence g is in PSPACE (`pspace_flip`).
5. Apply P = PSPACE to g to conclude that g is in P (`main`).

## Why the hypothesis is needed
The Result is equivalent to the Hypothesis (`reverse`). Given any PSPACE problem f, step 1 puts g in PSPACE. Applying the Result to g gives a polynomial-time decider for a ↦ not not f(flip(flip a)), which is f itself (`hl`). So an unconditional proof of the Result would prove PSPACE ⊆ P, which is open.

```lean
/-- The complement of `f` evaluated on the bitwise-negated input is decidable in polynomial
time, for every polynomial-space problem `f`. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InP (fun a => !f (a.map not))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says the same thing as `Result`: for every f in InPSPACE, the map a ↦ ¬f(map not a) is in InP. It doesn't claim anything extra. The last sentence of the English ("complementing and bit-flipping turn PSPACE problems into polynomial-time problems") only rephrases this.
- **FROM_WILD: NO.** `Result` is the Hypothesis with its variables renamed. The proof notes say so themselves (`reverse`): g ↦ ¬g(ā) is an involution, and PSPACE is closed under it without any assumption. The machine is the same; only the input and output alphabet maps are composed with negation. So `Result` ⇔ `Hypothesis` follows from known facts. Proving it uses the full hypothesis, but only through a trivial bijection on the problems. The conclusion carries no more content than "PSPACE ⊆ P" in disguise, so this counts as a restatement and fails the test. Anything new here is about the Lean modelling (rewiring a TM2's alphabet maps), not about mathematics.
- **NOVELTY:** These are textbook facts: deterministic space classes are closed under complement (run the machine and flip its answer) and under renaming the input symbols. So under P = PSPACE, the complement of any PSPACE problem, relabelled or not, is in P. P = PSPACE itself is still open. No source states this exact combination of complement and bit-flip, but it's a trivial corollary and not worth listing as new.
- **Verdict:** Don't keep it. It's a tautological reformulation of the hypothesis.
- Search: "PSPACE closed under complement P = PSPACE implies"
- Sources:
  - [UVA Theory Lecture 17-20 (space classes closed under complement)](https://www.cs.virginia.edu/~robins/cs6160/slides/Theory_Lecture_17-20.pdf)
  - [Princeton COS487 asst8 (PSPACE closure under complementation)](https://www.cs.princeton.edu/courses/archive/fall06/cos487/asst8.pdf)
  - [arXiv 2112.03877 (P vs PSPACE still open)](https://arxiv.org/pdf/2112.03877)
  - [Wikipedia: PSPACE](https://en.wikipedia.org/wiki/PSPACE)
