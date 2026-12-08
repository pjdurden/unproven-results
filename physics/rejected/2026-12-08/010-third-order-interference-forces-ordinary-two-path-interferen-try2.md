# Third-order interference forces ordinary two-path interference

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [010-third-order-interference-forces-ordinary-two-path-interferen-try2.lean](010-third-order-interference-forces-ordinary-two-path-interferen-try2.lean)

## Result
If a world has genuine third-order interference, it must also have ordinary (second-order) interference. Somewhere there are two disjoint sets of paths A and B, and a detector outcome o, where opening both does not give the sum of opening each one: prob(A∪B, o) ≠ prob(A, o) + prob(B, o). So a world cannot be classical (additive) at the level of pairs while being non-classical at the level of triples. Irreducible three-path interference cannot appear on its own; it always brings two-path interference with it. The converse is false: in ordinary quantum theory (a double slit) I2 ≠ 0 while I3 = 0.

## How it follows from the hypothesis
1. The hypothesis gives disjoint path sets A, B, C and an outcome o with I3(A,B,C;o) ≠ 0.
2. Since A and C are disjoint, and B and C are disjoint, the set A∪B is disjoint from C.
3. A short algebraic identity holds, using only the definitions of I2 and I3:
   I3(A,B,C;o) = I2(A∪B, C; o) − I2(A, C; o) − I2(B, C; o).
4. Suppose every disjoint pair had zero second-order interference. Then all three terms on the right side of step 3 would vanish, which would force I3 = 0 and contradict step 1.
5. So at least one of the disjoint pairs (A∪B, C), (A, C), (B, C) has I2 ≠ 0 at outcome o.

## Why the hypothesis is needed
In the world `w0`, no particle is ever detected, so every I2 term is 0 and the Result fails. This shows the Result is not true of every world. The Result also does not imply the hypothesis: any world following the Born rule with a working double slit has two-path interference and no third-order term. So what the hypothesis adds is the step "nonzero I3, therefore nonzero I2".

```lean
/-- The world shows ordinary two-path interference: some two disjoint sets of
paths, opened together, give a detection probability at some outcome that differs
from the sum of the probabilities with each set opened alone. Equivalently,
the detection statistics are not additive over disjoint path sets (not classical). -/
def Result (w : World) : Prop :=
  ∃ (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint A B ∧ I2 w A B o ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: 
- **MATCH.** The English claim gives the same existential statement as `Result`: there are disjoint A, B and an outcome o with I2 ≠ 0. The comments about the converse and about `w0` are extra commentary. They don't make the claim stronger. One small imprecision: "a world cannot be classical at pairs while non-classical at triples" is just the contrapositive. It adds nothing new.
- **FROM_WILD.** The step that matters is the identity I3(A,B,C) = I2(A∪B,C) − I2(A,C) − I2(B,C). It follows directly from the definitions of I2 and I3 and holds for any function on sets. It uses no physics, none of the `World` modelling fields, and nothing about whether the Born rule fails. The hypothesis only supplies a witness with I3 ≠ 0. The theorem is "any set function with a nonzero third difference has a nonzero second difference", which is pure combinatorics. Nothing in it rests on the wild part of the hypothesis. It would hold whether or not post-quantum interference exists.
- **NOVELTY.** This is the contrapositive of the first step of Sorkin's sum-rule hierarchy (I2 = 0 ⇒ I3 = 0 ⇒ I4 = 0 …), which Sorkin proved in 1994 using this same recursion. Secondary sources state it as standard: a grade-k theory, where I_{k+1} = 0, automatically satisfies all higher sum rules. The recursion I_{n+1} = I_n(A0∪A1, …) − I_n(A0, …) − I_n(A1, …) is written out explicitly in the literature. My search turned up only secondary sources that cite Sorkin, not his original paper.
- **Verdict.** Don't keep it. It's a well-known definitional identity presented as a consequence of exotic physics.
- **Search query:** "Sorkin quantum measure hierarchy I_n = 0 implies I_{n+1} = 0 interference terms".

Sources:
- [Sorkin, Quantum Measure Theory and its Interpretation (gr-qc/9507057)](https://arxiv.org/pdf/gr-qc/9507057)
- [gr-qc/9903015](https://www.arxiv.org/pdf/gr-qc/9903015) / [ar5iv version](https://ar5iv.arxiv.org/html/gr-qc/9903015)
- [quant-ph/0309092](https://www.arxiv.org/pdf/quant-ph/0309092)
- [Physics, Combinatorics and Hopf Algebras (hep-th/0408165)](https://arxiv.org/pdf/hep-th/0408165)
- [Schwinger's Picture of QM III (1909.07265)](https://arxiv.org/pdf/1909.07265)
- [A Bell Inequality Analog in Quantum Measure Theory (quant-ph/0605008)](https://arxiv.org/pdf/quant-ph/0605008)
