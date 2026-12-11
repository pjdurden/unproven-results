# Under the hypothesis, coNEXP is contained in non-uniform TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [084-under-the-hypothesis-conexp-is-contained-in-non-uniform-tc0-try1.lean](084-under-the-hypothesis-conexp-is-contained-in-non-uniform-tc0-try1.lean)

## Result
Take any language L whose complement is decided by a nondeterministic Turing machine in which every computation path has length at most 2^(n^k+k). Then L itself has threshold circuits of constant depth and polynomial size. In short, coNEXP ⊆ TC0. The `reverse` theorem below shows that this statement in turn implies NEXP ⊆ TC0. So, under the frozen definitions, the Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. **Gate relabelling.** A gate over wires `W` can be moved to wires `V` along an injective map `f`. The relabelled gate fires under valuation `u` exactly when the original gate fires under `u ∘ f` (`holds_mapE`). For threshold gates this uses `Finset.filter_map` and `Finset.card_map`. The relabelled gate's wires are the image of the original wires (`mapE_wires`).
2. **Gates depend only on their wires.** If two valuations agree on a gate's wires, the gate gives the same answer under both (`holds_congr`).
3. **Each layered circuit has exactly one consistent valuation.**
   - Existence: start from all-false and apply the update map "recompute every gate from the current values" over and over (`iterEval`). By induction on m, after m rounds every gate below level m has stopped changing (`iterate_stable`). If all levels are below d, the value after d rounds is a fixed point, which means it is consistent (`exists_consistent`).
   - Uniqueness: strong induction on level, using step 2 (`consistent_unique`).
4. **The negated circuit.** Add one gate on top: a negation of the old output, at level (old output level + 1). Old gates are relabelled along the injection `Fin s → Fin (s+1)` (`negCircuit`). The levels still increase along wires, so the result is a valid circuit.
5. **Consistency of the new circuit splits into two parts** (`negCircuit_consistent_iff`): the old gates read off the restricted valuation, and the new output equals the negation of the old output.
6. **The new circuit accepts x exactly when the old one rejects x** (`negCircuit_accepts`).
   - If both accepted, step 3's uniqueness would force the old output to be both true and false.
   - If the old circuit rejects, step 3's existence gives a valuation whose output is false. Extending it with a top gate set to true makes the new circuit accept.
7. **TC0 is closed under complement** (`tc0_compl`). Depth goes from d to d + 1 and the size constant from c to c + 2; the extra 2 handles n = 0.
8. **Conclusion.** If Lᶜ is in NEXP, the hypothesis puts Lᶜ in TC0, and step 7 puts L = Lᶜᶜ in TC0. The converse runs the same steps the other way round (`reverse`).

## Why the hypothesis is needed
Whether coNEXP ⊆ TC0 holds is open. The `reverse` theorem shows that the Result implies NEXP ⊆ TC0, so the two statements are equivalent. A proof of the Result without the hypothesis would therefore settle the open question of whether NEXP ⊆ TC0. The rest of the argument is unconditional circuit facts (unique evaluation, closure under complement), and these cannot produce small circuits for exponential-time languages by themselves.

```lean
/-- `L` is in coNEXP: its complement is accepted by an exponential-time NTM. -/
def InCoNEXP (L : Set (List Bool)) : Prop := InNEXP Lᶜ

/-- Every coNEXP language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InCoNEXP L → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping.** The Result is just the hypothesis with a complement taken.

- **Match.** The English headline "coNEXP ⊆ non-uniform TC0" says exactly what `Result` says. The extra sentence saying the two are equivalent refers to a separate `reverse` theorem that is not part of `Result`. That sentence is still true and trivial, so it doesn't make the claim overstate `Result`.
- **From the wild part: no.** The whole derivation is: if Lᶜ is in NEXP, the hypothesis puts Lᶜ in TC0, and then TC0 is closed under complement. Closure under complement is standard and unconditional: add a NOT gate on the output, raising depth by 1 and size by 1. Everything else is bookkeeping for the formal setup (unique evaluation, relabelling wires). The hypothesis is used exactly once, applied to Lᶜ. The authors' own `reverse` theorem shows Result ⇔ Hypothesis, so this is a restatement and adds nothing.
- **Novelty: known.** For any circuit class with negation, C ⊆ P/poly-style classes satisfy "NEXP ⊆ C iff coNEXP ⊆ C". This is textbook folklore. The literature routinely treats NEXP and coNEXP together against TC0 and ACC0; for example, Williams-style lower bounds are stated for (NEXP ∩ coNEXP). I ran one search, which found no paper presenting this as a result. That fits it being too trivial to state, not new.

Sources:
- [Wikipedia: TC0](https://www.wikipedia.org/wiki/TC0)
- [FOCS 2019 paper, (NEXP∩coNEXP)/1 vs ACC0](https://conferences.computer.org/focs/2019/pdfs/FOCS2019-7pBwCpNH4Mz2L4MJWVl6Xp/5bH6W7fQ2p6orrVK41vwvT/6uRcGCu7QvnBSeR7NgEm9f.pdf)
- [Williams, Weak Uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [Quantified Derandomization of Linear Threshold Circuits](https://arxiv.org/pdf/1709.07635)
- [Viola, ACC vs NEXP notes](https://khoury.northeastern.edu/~viola/classes/papers/accnexp.pdf)
