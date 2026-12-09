# If NEXP is in TC0, then coNEXP is in TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-then-conexp-is-in-tc0-try1.lean](084-if-nexp-is-in-tc0-then-conexp-is-in-tc0-try1.lean)

## Result
Suppose every language in nondeterministic exponential time has polynomial-size, constant-depth threshold circuits. Then every language whose complement is in NEXP (every coNEXP language) also has polynomial-size, constant-depth threshold circuits.

coNEXP problems ask whether no exponentially long witness exists. Two examples are checking tautologies of exponential size and confirming that a succinctly described exponential object has no solution. Nondeterminism is not known to be closed under complement, so NEXP machines are not known to decide these problems. Under the hypothesis, constant-depth threshold circuits would decide them anyway.

The converse also holds, so the Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. **Agreement.** Any two gate valuations that are consistent with a circuit agree on every gate. The proof is by induction on gate levels. A gate's value depends only on its input wires, and those wires come from gates at strictly lower levels (`Gate.holds_congr`, `ThrCircuit.agree`).
2. **Existence.** If every gate level is below `d`, a consistent valuation exists. Start from the all-false valuation and apply the map that evaluates every gate once, `d` times. By induction on `m`, every gate below level `m` stops changing after `m` rounds. So the `d`-th iterate is a fixpoint, which means it is consistent (`stepVal_stab`, `ThrCircuit.exists_val`).
3. **Complement circuit.** From a circuit `C`, build `C.compl`:
   - copy every gate of `C`, re-indexing wires through the embedding `Fin s ↪ Fin (s+1)`;
   - add one NOT gate on the old output, at level `level(out) + 1`;
   - make that NOT gate the new output.
   The level condition still holds (`complLevel_lt`). By steps 1 and 2, `C.compl` accepts `x` exactly when `C` rejects `x` (`compl_accepts`).
4. **Bounds.** The new circuit has size `s + 1` and depth `d + 1`. The size bound `n^c + c` becomes `n^(c+2) + (c+2)`, which also covers `n = 0`. So TC0 is closed under complement (`tc0_compl`).
5. **Main theorem.** Suppose the complement of `L` is in NEXP. The hypothesis puts that complement in TC0, and step 4 then puts `L` in TC0.
6. **Converse.** Take `L` in NEXP. The complement of its complement is `L`, so the Result applies to the complement and puts it in TC0. Step 4 then puts `L` in TC0.

## Why the hypothesis is needed
Without the hypothesis, the Result claims that every coNEXP language has polynomial-size, constant-depth threshold circuits. No one knows how to prove that, and it is as open as the hypothesis itself. The `reverse` theorem shows that the Result implies the hypothesis. So an unconditional proof of the Result would also settle whether NEXP is in TC0. The hypothesis is used only in step 5. All other steps are unconditional circuit constructions, so the circuits come only from the hypothesis.

```lean
/-- Every coNEXP language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean `Result` says that every L whose complement is in NEXP is in non-uniform TC0. That is coNEXP ⊆ TC0, which is exactly the English claim. The English also says the two statements are equivalent, and that is correct: the complement of a complement is the original language, and TC0 is closed under complement.
- **From wild: no.** The only content is that TC0 is closed under complement. You add one NOT gate at the output, so size grows by 1 and depth by 1. With that, "NEXP ⊆ TC0" and "coNEXP ⊆ TC0" say the same thing. The hypothesis is only passed through a basic closure property, and the writeup itself proves the two statements are equivalent. So the Result is a restatement of the Hypothesis, not a consequence of anything interesting in it. The Lean work (unique consistent valuations, the fixpoint argument, re-indexing gates) is just bookkeeping for "add a NOT gate". The Result is also weaker than standard corollaries of the hypothesis. NEXP ⊆ TC0 already gives NEXP = coNEXP, because TC0 ⊆ P/poly and the known result NEXP ⊆ P/poly ⇒ NEXP = MA gives NEXP = MA ⊆ coNEXP. Then coNEXP ⊆ TC0 follows at once.
- **Novelty: known.** Closure of non-uniform circuit classes under complement is textbook (Arora–Barak; Vollmer, *Introduction to Circuit Complexity*). The equivalence of NEXP ⊄ TC0 and coNEXP ⊄ TC0 is used implicitly throughout the lower-bound literature after Williams. I ran one search ("TC0 closed under complement NEXP in TC0 implies coNEXP"). It found no source that states this exact implication, which is expected for something this trivial. The results mention NEXP ⊄ TC0 as open, and the census argument for NEXP ⊆ coNEXP/poly.
- **Verdict:** not worth keeping. It is the hypothesis wrapped in a NOT gate.

Sources:
- [Williams, natural proofs (journal version)](https://people.csail.mit.edu/rrw/natural-journal.pdf)
- [Williams, weak uniformity (journal version)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [On the consistency of stronger lower bounds for NEXP (arXiv 2504.03320)](https://arxiv.org/abs/2504.03320)
- [FOCS 2019 paper](https://conferences.computer.org/focs/2019/pdfs/FOCS2019-7pBwCpNH4Mz2L4MJWVl6Xp/5bH6W7fQ2p6orrVK41vwvT/6uRcGCu7QvnBSeR7NgEm9f.pdf)
- [Wikipedia: TC0](https://en.wikipedia.org/wiki/TC0)
