# coNEXP has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [084-conexp-has-polynomial-size-constant-depth-threshold-circuits-try1.lean](084-conexp-has-polynomial-size-constant-depth-threshold-circuits-try1.lean)

## Result
Take any language whose complement is in nondeterministic exponential time (coNEXP). Such a language has non-uniform threshold circuits of polynomial size and constant depth. This includes, for example, checking that every one of exponentially many candidate certificates fails. That task is universal exponential verification rather than existential search. A converse is also proved: the Result implies the Hypothesis.

## How it follows from the hypothesis
1. **Gates depend only on their inputs.** If two wire valuations agree on a gate's input wires, the gate gives the same output under both (`Gate.holds_congr`).
2. **The consistent valuation is unique.** Gate levels strictly increase along wires. Strong induction on level shows that two valuations satisfying every gate's equation agree everywhere (`ThrCircuit.val_unique`).
3. **A consistent valuation always exists.** Start with all gates false and re-evaluate every gate once per round. After round k, every gate of level below k has a fixed value, by induction on k (`iter_stable`). Once k is larger than every level, the valuation satisfies every gate (`ThrCircuit.val_exists`).
4. **Relabelling gate indices preserves gate semantics.** If an injective map renames the wires, a gate's truth value is unchanged (`Gate.holds_map`). The map has to be injective because threshold gates count how many inputs are true.
5. **Negation construction.** Copy the circuit C into gate indices `0..size-1` and add one final `neg` gate reading C's output. That gate's level is one more than the output's level. So size and depth each grow by exactly 1, and the level condition still holds (`negate_level_lt`).
6. **The negated circuit computes the complement** (`negate_accepts`):
   - If the new circuit accepts, the copied part restricts to a consistent valuation of C. By step 2 it is C's only one, and in it C's output is false, so C rejects.
   - If C rejects, step 3 gives a consistent valuation of the new circuit. In it C's output must be false, so the new output is true.
7. **TC0 is closed under complement.** Apply step 6 with depth d+1 and size exponent c+2. The bound `n^c ≤ n^(c+2) + 1` covers the case n = 0 (`tc0_compl`).
8. **Main argument.** If Lᶜ is in NEXP, the Hypothesis puts Lᶜ in TC0. Step 7 then puts Lᶜᶜ = L in TC0. The converse runs the same steps in reverse.

## Why the hypothesis is needed
Without the Hypothesis, the Result would mean proving that every coNEXP language has polynomial-size constant-depth threshold circuits. That is an open problem. Proving it would prove the Hypothesis too, because `reverse` shows the two statements are equivalent. The Hypothesis is the only source of circuits for exponential-time languages. Everything else in the proof is the closure argument, which does not depend on it.

```lean
/-- coNEXP is contained in non-uniform TC0: every language whose complement lies in
nondeterministic exponential time has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English headline ("coNEXP has polynomial-size constant-depth threshold circuits") says the same thing as Result: ∀L, InNEXP Lᶜ → InTC0 L. The text also mentions a converse ("Result implies Hypothesis"). That converse is not part of the Lean Result checked here, so it is an extra claim, but only a side remark. The main claim matches.

FROM_WILD is NO because Result is the Hypothesis restated. Non-uniform TC0 is closed under complement in a trivial way: add one NOT gate on the output, so size and depth each grow by 1. That makes "NEXP ⊆ TC0" and "coNEXP ⊆ TC0" equivalent by textbook reasoning, and the write-up admits this by proving the reverse direction. Almost all of the proof's real work (unique and existing gate valuations, relabelling, the negation gadget) is about the circuit model, not the wild assumption. The Hypothesis is used once, applied to the single language Lᶜ, and the closure lemma does the rest. The result adds nothing beyond the hypothesis itself.

NOVELTY is KNOWN because closure of TC0 (and P/poly, AC0, etc.) under complement is standard folklore. So "NEXP ⊆ TC0 ⇔ coNEXP ⊆ TC0" is a well-known observation. The search found no dedicated paper, which fits a fact too trivial to publish separately. Literature that treats NEXP ⊄ TC0 as an open goal: [arXiv 1709.07635](https://arxiv.org/pdf/1709.07635), [Chen, arXiv 1805.10698](https://arxiv.org/pdf/1805.10698), [FOCS 2019](https://conferences.computer.org/focs/2019/pdfs/FOCS2019-7pBwCpNH4Mz2L4MJWVl6Xp/5bH6W7fQ2p6orrVK41vwvT/6uRcGCu7QvnBSeR7NgEm9f.pdf). On related non-uniform NEXP and coNEXP facts: [Thapen, arXiv 2504.03320](https://arxiv.org/abs/2504.03320v1).

Verdict: not worth keeping.
