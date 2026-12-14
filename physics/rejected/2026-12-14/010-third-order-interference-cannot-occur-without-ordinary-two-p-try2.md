# Third-order interference cannot occur without ordinary two-path interference, and needs at least three slits

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [010-third-order-interference-cannot-occur-without-ordinary-two-p-try2.lean](010-third-order-interference-cannot-occur-without-ordinary-two-p-try2.lean)

## Result
Take any multi-slit world (only nonnegative, subnormalised detection statistics with nothing detected when every slit is closed) that shows genuine third-order interference. Two things then follow:

1. The world has at least three paths.
2. Ordinary interference shows up in some two-path experiment. There are disjoint path sets X, Y and a detector outcome o where opening X and Y together does not give the classical sum: prob(X ∪ Y, o) ≠ prob(X, o) + prob(Y, o).

So the hierarchy of interference orders has no gaps. A world whose probabilities add classically over alternative paths can never show third-order interference. The proof also gives a quantitative version. If I3 has size ε at outcome o, then one of three two-path terms built from the same slits, at the same outcome, has size at least ε/3.

## How it follows from the hypothesis
1. **Decomposition identity.** For any path sets, I3(A,B,C,o) = I2(A∪B, C, o) − I2(A, C, o) − I2(B, C, o). This is pure algebra: the nine probability terms cancel in pairs (`I3_eq`).
2. **Disjointness carries over.** If A, B, C are pairwise disjoint, then A∪B and C are disjoint, and so are A and C, and B and C. All three terms on the right are therefore genuine two-path interference terms of disjoint path sets.
3. **No gaps in the hierarchy.** Suppose every disjoint two-path term vanished at every outcome. Then by step 1 the hypothesised nonzero I3 would be 0 − 0 − 0 = 0, a contradiction. So some I2 ≠ 0.
4. **Each of the three path sets has an open slit.** Suppose one of A, B, C is empty. The `blocked` axiom says prob(∅, o) = 0, and then the seven terms of I3 cancel identically. So a nonzero I3 forces A, B and C all to be nonempty.
5. **Counting slits.** A, B, C are pairwise disjoint and nonempty, so |A ∪ B ∪ C| = |A| + |B| + |C| ≥ 3. This uses inclusion-exclusion with empty intersections. Since A ∪ B ∪ C is a subset of the nPaths slits, nPaths ≥ 3.

## Why the hypothesis is needed
The world `w0` has three slits but never detects anything. Every probability is 0, so every two-path term I2 is 0 and the second part of Result fails. The modelling assumptions alone (nonnegativity, blocking, subnormalisation) therefore do not force any interference. What forces ordinary interference here is the nonzero third-order term. The converse is false, as expected: Born-rule worlds have I2 ≠ 0 but I3 = 0.

```lean
/-- A world is non-classical with at least three slits: it has at least three paths,
and some two-path experiment at some detector outcome violates the classical sum
rule prob(X ∪ Y) = prob X + prob Y for disjoint X, Y. -/
def Result (w : World) : Prop :=
  3 ≤ w.nPaths ∧
    ∃ (X Y : Finset (Fin w.nPaths)) (o : Fin w.nOut), Disjoint X Y ∧ I2 w X Y o ≠ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says only two things: nPaths ≥ 3, and some disjoint two-path term I2 ≠ 0. The English write-up claims more than that:
  - It claims a quantitative bound: if |I3| = ε, then one of three specific two-path terms at the same outcome is at least ε/3. That bound is not in `Result`.
  - It claims the hierarchy has "no gaps" in general, which is about all orders. `Result` is only about orders 2 and 3.
  - It says the I2 term comes from the same slits and the same outcome. `Result` only asserts that some X, Y, o exist.
  
  The English overclaims, so the answer is NO.
- **FROM_WILD.** The I2 part is the contrapositive of the identity I3(A,B,C) = I2(A∪B,C) − I2(A,C) − I2(B,C). That is algebra over any real-valued set function. The nPaths ≥ 3 part uses only `blocked` plus counting disjoint nonempty sets. Nothing physical about post-Born interference is used. Any function on finite sets with a nonzero I3 would do, so I3 ≠ 0 only acts as a "some value is nonzero" premise. A world with I2 ≡ 0 is a classical measure, so it has I3 ≡ 0. This is a standard fact, not a consequence of the wild hypothesis.
- **NOVELTY.** This is Sorkin's own hierarchy observation (gr-qc/9401003): if I_n vanishes, then I_{n+1} vanishes. Classical probability is the case I_2 = 0, and quantum theory is the case I_3 = 0. Salgado (gr-qc/9903015) gives the recursion that writes I_{n+1} in terms of I_n, which is the same as the identity in step 1. Chryssomalakos and Durdevich state the same implication for disjoint families. The ε/3 bound is just the triangle inequality applied to that identity. That pairwise-disjoint nonempty sets need at least 3 slits is trivial.
- Search: "Sorkin quantum measure theory I_n = 0 implies I_{n+1} = 0 hierarchy interference".
- Sources: [Sorkin, gr-qc/9401003](https://arxiv.org/pdf/gr-qc/9401003); [Salgado, gr-qc/9903015](https://arxiv.org/abs/gr-qc/9903015); [quant-ph/0309092 (Higher Order Measures)](https://ar5iv.labs.arxiv.org/html/quant-ph/0309092); [0906.0294](https://arxiv.org/pdf/0906.0294); [1909.07265](https://arxiv.org/pdf/1909.07265).
- Verdict: don't keep it. It's a textbook contrapositive presented as a consequence of post-quantum physics.
