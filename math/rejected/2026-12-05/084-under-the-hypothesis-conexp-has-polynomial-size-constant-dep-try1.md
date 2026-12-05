# Under the hypothesis, coNEXP has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [084-under-the-hypothesis-conexp-has-polynomial-size-constant-dep-try1.lean](084-under-the-hypothesis-conexp-has-polynomial-size-constant-dep-try1.lean)

## Result
Take any language L whose complement is in nondeterministic exponential time. Then L has non-uniform threshold circuits of polynomial size and constant depth. In short, coNEXP ⊆ TC0. The converse also holds and is proved below as `reverse`. So the result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. **Gates can be relabeled.** If a gate's input wires are renamed by an injective map, it computes the same thing under the renamed valuation (`Gate.holds_map`, `Gate.wires_map`). A gate's value depends only on the values on its own wires (`Gate.holds_congr`).
2. **Consistent valuations are unique.** Take two valuations that both agree with every gate. They agree on all gates below level k, by induction on k (`consistent_unique`).
3. **Consistent valuations exist.** Start from the all-false valuation and recompute every gate from the previous round. After round k, gates below level k never change again (`iter_stable`). After more rounds than the highest level, the valuation is consistent (`exists_consistent`).
4. **A negated circuit.** Given a circuit whose levels are all below d, build a new one (`negCircuit`). Every old gate moves up one index, and a new output gate at level d negates the old output. Its levels still increase strictly along wires.
5. **It accepts exactly the inputs the old circuit rejects** (`negCircuit_accepts`).
   - If the new circuit accepts, restricting its valuation gives a consistent valuation of the old circuit whose output is false. By step 2, that is the only consistent valuation, so the old circuit rejects.
   - If the old circuit rejects, step 3 gives a consistent valuation with a false output. Adding a true value for the new gate makes the new circuit accept.
6. **TC0 is closed under complement** (`tc0_compl`). Size n^c + c becomes at most n^(c+2) + (c+2), and depth d becomes d + 1.
7. **Main proof.** If Lᶜ is in NEXP, the hypothesis puts Lᶜ in TC0. Step 6 puts Lᶜᶜ = L in TC0. For `reverse`, apply Result to Lᶜ, using Lᶜᶜ = L, and then apply step 6.

## Why the hypothesis is needed
Whether coNEXP has polynomial-size circuits, even unbounded-depth Boolean ones, is open. A proof would be a major lower-bound breakthrough. The hypothesis supplies the circuits for NEXP. The argument above turns them into circuits for coNEXP. The `reverse` theorem shows Result is exactly as strong as the hypothesis, so it cannot be proved with less.

```lean
/-- coNEXP is contained in non-uniform TC0. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English headline "coNEXP ⊆ non-uniform TC0" says what `Result` says (`∀ L, InNEXP Lᶜ → InTC0 L`). The English also claims the converse (`reverse`). That claim is not part of `Result`, but it is proved separately and is accurate, so the English adds nothing false.
- **From wild:** The proof is the hypothesis applied to Lᶜ, followed by the textbook fact that non-uniform TC0 is closed under complement (add one NOT gate on the output, which raises depth by 1). Steps 1–5 are just modelling bookkeeping: they show the circuit semantics in this formalization has a unique consistent valuation. The write-up itself proves `reverse` and calls the Result "equivalent to the hypothesis", so the Result restates the hypothesis. NEXP ⊆ C/poly ⇔ coNEXP ⊆ C/poly holds for any non-uniform class C closed under complement. This adds no mathematical content beyond the hypothesis and is not worth keeping.
- **Novelty:** Closure of TC0/poly under complement is standard, and the equivalence follows in one line from it. The search found no paper that states the implication as its own result, because it is too trivial to state. The surrounding literature treats NEXP ⊄ TC0/poly as the open target, for example Williams' natural-proofs and weak-uniformity papers and Chen–Williams.

Sources:
- [Williams, Natural proofs vs. derandomization (natural-journal.pdf)](https://people.csail.mit.edu/rrw/natural-journal.pdf)
- [Weak uniformity paper (WeakUniformity-journal-rev.pdf)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [arXiv 2504.03320 (consistency of NEXP lower bounds)](https://arxiv.org/html/2504.03320v3)
- [ECCC TR19-167](https://eccc.weizmann.ac.il/report/2019/167/revision/2/download)
- [Wikipedia: TC0](https://en.wikipedia.org/wiki/TC0)
