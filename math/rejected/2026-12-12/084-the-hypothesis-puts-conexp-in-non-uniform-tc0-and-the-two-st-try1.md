# The hypothesis puts coNEXP in non-uniform TC0, and the two statements are equivalent

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [084-the-hypothesis-puts-conexp-in-non-uniform-tc0-and-the-two-st-try1.lean](084-the-hypothesis-puts-conexp-in-non-uniform-tc0-and-the-two-st-try1.lean)

## Result
Let L be any language whose complement can be decided by a nondeterministic Turing machine in exponential time, so L is in coNEXP. Then L has polynomial-size, constant-depth threshold circuits, one circuit for each input length. The circuits may use negation and unbounded fan-in AND, OR and threshold gates.

## How it follows from the hypothesis
1. **Re-indexing gates** (`Gate.map`, `Gate.wires_map`, `Gate.holds_map`). A gate can be moved along an injection of wire types. Its wires move with it, and its truth value is the old value read through the injection. For threshold gates this uses the fact that filtering a mapped finset gives the same result as mapping the filtered finset.
2. **Each circuit has exactly one consistent valuation.**
   - Uniqueness (`val_unique`) goes by strong induction on gate level. Each gate depends only on its wires (`Gate.holds_congr`), and every internal wire comes from a strictly lower level.
   - Existence (`val_exists`) goes by well-founded recursion on level.
   - So a circuit accepts x exactly when this one valuation is true at the output (`accepts_iff`).
3. **Negating a circuit** (`ThrCircuit.negate`). Add one new NOT gate that reads the old output, and make it the new output. Its level is one above the old output's level. Old gates are re-indexed with `Fin.castSucc`, and the level conditions still hold (`negLevel_lt`). Extending the old valuation by the negated output value gives the valuation of the new circuit, by steps 1 and 2. So the new circuit accepts x exactly when the old one rejects it (`negate_accepts`).
4. **TC0 is closed under complement** (`inTC0_compl`). Depth d becomes d+1, and the size bound n^c + c becomes n^(c+2) + (c+2). The case n = 0 is handled separately.
5. **Main.** If Lᶜ is in NEXP, the hypothesis puts Lᶜ in TC0. Step 4 then puts Lᶜᶜ = L in TC0.
6. **Reverse.** Given L in NEXP, the complement of Lᶜ is L, which is in NEXP. So the Result puts Lᶜ in TC0, and step 4 then puts L in TC0.

## Why the hypothesis is needed
The Result and the hypothesis imply each other (theorem `reverse`). A proof of the Result outright would therefore show that NEXP is in non-uniform TC0, which is open. No known unconditional argument places coNEXP in polynomial-size constant-depth threshold circuits.

```lean
/-- coNEXP is contained in non-uniform TC0. -/
def Result : Prop :=
  ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English result matches the Lean `Result` exactly. A language whose complement is in NEXP (all computation paths bounded by 2^(n^k+k)) is in non-uniform TC0: size n^c+c, depth d, with negation, AND, OR and threshold gates. The extra claim that the two statements are equivalent is backed by the separate `reverse` theorem, and it is true. It doesn't overstate the Result.
- **FROM_WILD:** The Result is just the Hypothesis with complements swapped. The only step in between is that non-uniform TC0 is closed under complement: add one NOT gate on top, so depth goes up by 1 and size by 1. That is a textbook fact about circuit classes. The proof itself says the Result and the Hypothesis are equivalent, so it is a restatement. NEXP ⊆ TC0 ⇔ coNEXP ⊆ TC0 holds for any class closed under complement, and the wild content is not used in any real way. The Lean work (unique valuations, re-indexing gates along `Fin.castSucc`) is formal bookkeeping, not mathematical content. Not worth keeping.
- **NOVELTY:** It is folklore that circuit classes are closed under complement, so NEXP ⊆ C ⇔ coNEXP ⊆ C for such classes. Whether NEXP ⊄ TC0 holds is a well-known open problem, but this equivalence adds nothing to it. One search ("NEXP in TC0 open problem coNEXP non-uniform TC0 closed under complement") confirmed the problem is still open and found no new framing. I didn't find a source that states the complement-closure point explicitly, because it is too elementary to get written up. Sources:
  - [Williams, natural proofs / NEXP vs TC0](https://people.csail.mit.edu/rrw/natural-journal.pdf)
  - [Williams, Weak Uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
  - [ECCC TR12-059](https://eccc.weizmann.ac.il/report/2012/059/download)
  - [Quantified derandomization of linear threshold circuits (arXiv 1709.07635)](https://arxiv.org/pdf/1709.07635)
  - [Wikipedia: TC0](https://en.wikipedia.org/wiki/TC0)
