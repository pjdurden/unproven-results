# Every language whose complement is in nondeterministic exponential time has polynomial-size, constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [084-every-language-whose-complement-is-in-nondeterministic-expon-try1.lean](084-every-language-whose-complement-is-in-nondeterministic-expon-try1.lean)

## Result
If the complement of a language `L` is decidable in nondeterministic exponential time, then `L` itself has polynomial-size constant-depth threshold circuits. In class language: `coNEXP ⊆ TC0`, non-uniformly. The proof also gives the converse implication, so the two statements are equivalent.

## How it follows from the hypothesis
1. `Gate.map` transports a gate along an injective relabelling of wires; `wires_map` and `holds_map` show the wire set is the image and the truth value is unchanged when the valuation is precomposed (the threshold case uses `card_image_of_injective`).
2. `holds_congr`: a gate's value depends only on the values on its own wires. `Gate.bval` is the classical Boolean value of a gate, with `bval_eq_true` and `bval_congr` mirroring (2).
3. `unique`: a threshold circuit has at most one consistent valuation per input. Induction on a bound for the level, using `level_lt` to push the wires into the inductive hypothesis, then (2).
4. `approx` / `approx_stable` / `approx_spec` / `exists_consistent`: iterating "recompute every gate from the previous stage" stabilises on gates of level below the stage number, so every circuit has at least one consistent valuation. With (3): exactly one.
5. `cnot`: given `C`, build `C.cnot` with one extra gate, a negation reading the old output, all old gates relabelled by `Sum.map id Fin.castSucc`, and the new level set above the supremum of the old levels. Acyclicity is checked in both cases of `Fin.lastCases`.
6. `cnot_holds_last`, `cnot_holds_cast`, `cnot_restrict`, `cnot_extend`, `cnot_accepts`: `C.cnot` accepts exactly when `C` does not. Forward uses (3) plus the restriction of the valuation along `castSucc`; backward uses (4) to produce a valuation of `C` and extends it by `true`.
7. `tc0_compl`: size grows by one, absorbed into `n^(c+2) + (c+2)` via `size_bound`, and depth by two, so `TC0` is closed under complement.
8. Hypothesis applied to `compl L` gives `InTC0 (compl L)`; step 7 turns that into `InTC0 (compl (compl L))`, which is `InTC0 L` by `compl_compl_eq`.

## Why the hypothesis is needed
Nothing in the frozen definitions links a nondeterministic machine to any circuit; the only source of a circuit family for an exponential-time computation is the hypothesis. The extra content beyond it is that the conclusion is about `L`, not about the language actually assumed to be in `NEXP`: getting there needs the full construction of a negated threshold circuit together with existence and uniqueness of consistent valuations, which is where the real work lies, since `ThrCircuit.Accepts` is an existential over valuations and so is not automatically complementable.

```lean
/-- The complement of a language. -/
def compl (L : Set (List Bool)) : Set (List Bool) := {x | x ∉ L}

/-- Every language whose complement is in nondeterministic exponential time has
polynomial-size, constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ L : Set (List Bool), InNEXP (compl L) → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **MATCH.** The headline English sentence is exactly `Result`: `InNEXP (compl L) → InTC0 L`, i.e. non-uniform coNEXP ⊆ TC0. No overclaim in the headline. (Minor quibble: the "## Result" prose asserts "the proof also gives the converse implication, so the two statements are equivalent" ,  that converse is not part of `Result` and is not formalized. It is a true remark, since closure under complement is an iff, but it is editorial padding outside the stated theorem. Not enough to fail MATCH.)
- **FROM_WILD: NO.** This is the textbook triviality "non-uniform TC0 is closed under complement," instantiated at `compl L`. The entire mathematical content is step 7 (`tc0_compl`), which holds unconditionally and is known: negating the output of a constant-depth poly-size circuit costs one gate and one level. The hypothesis enters exactly once, as `Hypothesis (compl L)`, with no interaction between the wild part and the new content. Replace NEXP with any class whatsoever and the same proof runs verbatim; the proof never looks at `NTM`, `InNEXP`, `2^(n^k+k)`, or anything else exponential-time-ish ,  the write-up concedes this ("Nothing in the frozen definitions links a nondeterministic machine to any circuit"). That is the signature of decorative/instantiated use.
- The "why the hypothesis is needed" section argues the real work is complementing `ThrCircuit.Accepts`, which is an existential over valuations. That is a genuine Lean-formalization burden (existence + uniqueness of consistent valuations), but it is an artifact of the chosen encoding, not mathematics: in the standard definition a circuit computes a function and complementation is a one-line observation. Formalization overhead is not novelty.
- Also note the English framing of the hypothesis ("with a free advice table") versus `InTC0`, which quantifies `∀ n ∃ C` ,  the non-uniformity is already baked in, so nothing is being discovered about advice either.
- **NOVELTY: KNOWN.** TC0 (like AC0, NC1, P/poly and every non-uniform circuit class defined by output-gate-agnostic resources) being closed under complement is standard ,  see Vollmer, *Introduction to Circuit Complexity*, and the Wikipedia TC0 page's definition. The literature treats "NEXP ⊄ TC0" and "coNEXP ⊄ TC0" as interchangeable precisely because of this; e.g. Williams' work on NEXP lower bounds and (NEXP ∩ coNEXP)/1 vs ACC0 relies on such closure freely, and no paper states coNEXP ⊆ TC0 as a result because it is the same statement as NEXP ⊆ TC0.
- Searches run: "TC0 closed under complement non-uniform circuit class coNEXP"; "\"NEXP\" \"TC0\" containment implies coNEXP in TC0 non-uniform". Neither turned up anyone bothering to state this as a theorem ,  consistent with it being folklore too routine to publish, not with it being new.
- **Verdict: not worth keeping.** It is a restatement of the hypothesis under a known closure property.

Sources: [TC0 (Wikipedia)](https://en.wikipedia.org/wiki/TC0), [Williams, Natural Proofs versus Derandomization / weak uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf), [FOCS 2019: lower bounds for (NEXP ∩ coNEXP)/1](https://conferences.computer.org/focs/2019/pdfs/FOCS2019-7pBwCpNH4Mz2L4MJWVl6Xp/5bH6W7fQ2p6orrVK41vwvT/6uRcGCu7QvnBSeR7NgEm9f.pdf), [Quantified Derandomization of Linear Threshold Circuits](https://arxiv.org/pdf/1709.07635)
