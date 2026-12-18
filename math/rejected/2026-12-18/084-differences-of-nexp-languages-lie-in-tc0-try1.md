# Differences of NEXP languages lie in TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [084-differences-of-nexp-languages-lie-in-tc0-try1.lean](084-differences-of-nexp-languages-lie-in-tc0-try1.lean)

## Result
Let L₁ and L₂ be any two languages in NEXP. Then L₁ \ L₂, the words in L₁ but not in L₂, has non-uniform TC0 circuits: polynomial size, constant depth, threshold gates.

Some special cases:
- Take L₁ to be the set of all words. It is in NEXP via a machine that halts at once in an accepting state. The result then says coNEXP ⊆ TC0. The hypothesis is about *finding* an exponential-size witness, yet it also gives small constant-depth circuits that *certify that no witness exists*.
- Intersecting an NEXP language with a coNEXP language gives exponential-time analogues of DP, and these are also in TC0.

The `reverse` theorem below shows the result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. **Each circuit has exactly one consistent valuation.** This holds for any circuit whose levels strictly increase along wires, on any input x (`GCirc.eval_cons`, `GCirc.cons_eq_eval`).
   - Start from the all-false valuation and repeatedly recompute every gate.
   - By induction on t, every gate of level below t is stable after t rounds (`iter_stable`). So after (maximum level + 1) rounds the valuation is consistent.
   - A similar induction shows any other consistent valuation agrees with it gate by gate.
2. **Relabelling gates.** A circuit indexed by any finite type can be turned back into a `ThrCircuit` through an equivalence with `Fin m`. Size (the cardinality), levels and accepted inputs are unchanged (`Gate.map`, `Gate.holds_map`, `GCirc.toThr_accepts`).
3. **Apply the hypothesis.** It gives TC0 families (C₁ₙ) for L₁ and (C₂ₙ) for L₂, with depths d₁, d₂ and size exponents c₁, c₂.
4. **Build the combined circuit** (`diffG`). Place disjoint copies of C₁ and C₂ side by side and add two gates:
   - N = ¬(output of C₂), at level ℓ₂(out) + 1;
   - A = (output of C₁) ∧ N, at level ℓ₁(out) + ℓ₂(out) + 2.

   Levels still strictly increase along wires. All levels are below d₁ + d₂ + 1. The size is s₁ + s₂ + 2 ≤ n^(c₁+c₂+4) + (c₁+c₂+4) (`pow_add_pow_le`).
5. **Correctness** (`diffG_acc`).
   - Suppose the combined circuit accepts x. Restricting its valuation to the two copies gives consistent valuations of C₁ and C₂, with C₁ true and C₂ false at the output. By the uniqueness in step 1, C₂ cannot accept x.
   - Suppose C₁ accepts x and C₂ does not. C₂'s canonical valuation exists by step 1 and is false at the output. Extend it by hand to N and A.

   So the combined circuit accepts x exactly when x ∈ L₁ \ L₂.
6. **Conclusion.** Relabelling with step 2 gives the required `ThrCircuit` family.

## Why the hypothesis is needed
The result is equivalent to the hypothesis. The empty language is in NEXP, via a machine with no transitions and no accepting state. Setting L₂ = ∅ gives back NEXP ⊆ TC0 (`reverse`). The result therefore implies NEXP ⊆ P/poly, which is open, so no proof can avoid the hypothesis.

Beyond the hypothesis itself, the result adds coNEXP. Complements of NEXP languages are not known to be in NEXP, so the hypothesis cannot be applied to them directly. The circuit-level argument in steps 1 and 5 handles them.

```lean
def Result : Prop :=
  ∀ L₁ L₂ : Set (List Bool), InNEXP L₁ → InNEXP L₂ → InTC0 (L₁ \ L₂)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says "L₁ \ L₂ has non-uniform TC0 circuits for any L₁, L₂ in NEXP". That is exactly what `Result` says. The coNEXP and "exponential DP" special cases are correct instances, and the equivalence claimed in `reverse` (L₂ = ∅, which is in NEXP) is also correct. The English does not overclaim.
- **FROM_WILD: NO.** This is a restatement plus trivial closure.
  - `Result` is logically equivalent to `Hypothesis`: set L₂ = ∅ in one direction, and in the other combine the two circuits with ¬ and ∧. The authors admit this equivalence themselves.
  - Everything the result adds comes from a textbook fact: non-uniform TC0 is closed under complement and under intersection. You add one NOT gate and one AND gate, so depth grows by a constant and size by +2.
  - So "NEXP ⊆ TC0 ⇒ coNEXP ⊆ TC0 ⇒ NEXP ∖ NEXP ⊆ TC0" is immediate. The selling point, that the hypothesis is about finding a witness but certifies that none exists, is the standard observation that non-uniform circuit classes don't care about complement.
  - The Lean work in steps 1, 2, 4 and 5 (unique valuation, relabelling, the combined circuit) is plumbing to check that closure inside this particular encoding. It is not mathematical content. Nothing here uses the hypothesis beyond instantiating it twice.
- **NOVELTY: KNOWN.** Closure of non-uniform circuit classes (P/poly, TC0/poly) under Boolean operations is folklore, so NEXP ⊆ C/poly ⇔ coNEXP ⊆ C/poly for any such C. The hypothesis itself, NEXP ⊄ TC0/poly, is a well-known open problem. My single search turned up surveys and papers on that open problem and on Williams-style lower bounds. None of them states the trivial complement corollary explicitly, because it is too elementary to be written up.
  - Sources: [Williams survey (UMD)](https://www.cs.umd.edu/users/gasarch/TOPICS/ryan/survey.pdf), [Williams weak uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf), [ECCC 2018/199](https://eccc.weizmann.ac.il/report/2018/199/download), [ECCC 2019/167](https://eccc.weizmann.ac.il/report/2019/167/revision/2/download), [AI and the Power of Nonuniform Circuits](https://tagteam.harvard.edu/hub_feeds/3912/feed_items/16586180), [Wikipedia TC0](https://en.wikipedia.org/wiki/TC0).
- **Verdict:** not worth keeping. It is the hypothesis repackaged together with closure of TC0/poly under ¬ and ∧.
