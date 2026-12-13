# Under the hypothesis, coNEXP has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [084-under-the-hypothesis-conexp-has-polynomial-size-constant-dep-try1.lean](084-under-the-hypothesis-conexp-has-polynomial-size-constant-dep-try1.lean)

## Result
Take any language whose complement is decidable by a nondeterministic Turing machine in time 2^(n^k+k). Then the language itself has non-uniform threshold circuits of polynomial size and constant depth. In short, coNEXP ⊆ TC0. A converse is also proved: this statement implies the hypothesis, so the two are equivalent.

The result is notable because nothing is known to make NEXP closed under complement. Here the NEXP machine guarantees nothing at all about inputs it rejects, yet those inputs still get small, shallow circuits.

## How it follows from the hypothesis
1. **Changing the gate index type.** Gates are relabelled along the embedding `lift : Fin n ⊕ Fin s ↪ Fin n ⊕ Fin (s+1)`. Relabelling keeps the wire set (`Gate.wires_map`). A gate's truth value after relabelling equals its value under the pulled-back assignment (`Gate.holds_map`).
2. **Gates only read their own wires.** If two assignments agree on a gate's wires, the gate has the same value under both (`Gate.holds_congr`).
3. **Exactly one consistent valuation.**
   - Existence (`ThrCircuit.exists_consistent`): induction on a level bound m builds a valuation that is consistent at every gate with level below m. Gates of level m are then evaluated using values from lower levels only.
   - Uniqueness (`ThrCircuit.consistent_unique`): induction on levels shows any two consistent valuations agree.
4. **The negated circuit.** Add one negation gate on top of the old output, with level d. The size grows by 1 and the depth bound by 1, and `level_lt` still holds (`compl_level_lt`). Steps 1 to 3 show the new circuit accepts exactly the inputs the old one rejects (`complCircuit_accepts`).
5. **TC0 is closed under complement.** The constants change from (d, c) to (d+1, c+2), since n^c + c + 1 ≤ n^(c+2) + c + 2 for every n, including n = 0 (`tc0_compl`).
6. **Main theorem.** For L in NEXP, the hypothesis puts L in TC0, and step 5 puts Lᶜ in TC0. Conversely, if L is in NEXP, the Result puts Lᶜ in TC0, and step 5 gives Lᶜᶜ = L in TC0.

## Why the hypothesis is needed
The Result is equivalent to the hypothesis (`reverse`). Proving it outright would show that every NEXP language has polynomial-size constant-depth threshold circuits, and that question is open. The only unconditional ingredient is that TC0 is closed under complement. The real content, that exponential-time nondeterministic computations (here, their complements) fit into polynomial-size TC0, comes entirely from the hypothesis.

```lean
/-- coNEXP is contained in non-uniform TC0: the complement of every NEXP language
has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP L → InTC0 Lᶜ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says that for every L in NEXP, Lᶜ is in non-uniform TC0. That is the same as coNEXP ⊆ TC0, which is what the English claims. The proved converse is also stated correctly. One sentence oversells it, though: "notable because nothing is known to make NEXP closed under complement… those inputs still get small, shallow circuits." The closure under complement here belongs to TC0, not NEXP. The rejected inputs get circuits only because negating the output gate is free. This framing is misleading, but it doesn't change what the formal statement says, so MATCH stays YES.
- **Not from the wild part.** The proof only uses the hypothesis to put L in TC0. Everything after that is the fact that TC0 is closed under complement: add one NOT gate on top, which costs depth +1 and size +1. The writeup itself proves `reverse`, which shows Result ⇔ Hypothesis. So the Result is the hypothesis restated through a trivial closure property. All the Lean work goes into circuit-semantics bookkeeping (relabelling gates, showing exactly one consistent valuation exists, constant arithmetic), which is modelling plumbing, not mathematics. The wild ingredient, exponential nondeterministic search fitting into polynomial-size TC0, is passed through untouched. It is never used in a way that produces something new.
- **Novelty.** "NEXP ⊆ TC0/poly ⇔ coNEXP ⊆ TC0/poly" is folklore. Non-uniform circuit classes closed under negation are trivially closed under complement, which is why the literature states lower-bound targets as "NEXP ⊄ TC0/poly" without separating them. A search ("TC0 closed under complement NEXP ⊆ TC0 coNEXP non-uniform") turned up no source that states the equivalence as a result, because it's too basic to be written up. It did turn up the standard context: NEXP vs TC0/poly is open, Williams-program papers, and TC0/poly = non-uniform TC0. I'm marking this KNOWN as an immediate consequence of textbook facts, not because one specific paper states it.
- **Verdict:** not worth keeping. It is a restatement of the hypothesis.

Sources:
- [Williams, weak uniformity (journal rev)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [Williams, natural proofs (journal)](https://people.csail.mit.edu/rrw/natural-journal.pdf)
- [Williams, ACC lower bound for NEXP](https://khoury.northeastern.edu/~viola/classes/papers/accnexp.pdf)
- [Chen–Tell, STOC 2019 TC0 slides](https://chen-lijie.github.io/STOC_2019_TC0_slides.pdf)
- [ECCC TR12-059](https://eccc.weizmann.ac.il/report/2012/059/download)
- [ECCC TR19-167](https://eccc.weizmann.ac.il/report/2019/167/revision/2/download)
- [ECCC TR04-014](https://eccc.weizmann.ac.il/report/2004/014/download)
- [Johannsen, LC98](https://www.ifi.lmu.de/institut/personen/jjohannsen/jj_papers/lc98.pdf)
- [core.ac.uk 43709328](https://core.ac.uk/download/43709328.pdf)
- [core.ac.uk 357225284](https://core.ac.uk/download/357225284.pdf)
- [Wikipedia: TC0](https://en.wikipedia.org/wiki/TC0)
