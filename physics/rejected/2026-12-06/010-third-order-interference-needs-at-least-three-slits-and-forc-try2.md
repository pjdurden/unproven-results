# Third-order interference needs at least three slits and forces ordinary two-path interference

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [010-third-order-interference-needs-at-least-three-slits-and-forc-try2.lean](010-third-order-interference-needs-at-least-three-slits-and-forc-try2.lean)

## Result

Take any multi-slit world with genuine third-order interference: some three disjoint groups of slits have a nonzero Sorkin term I3 at some detector pixel. Two things then hold.

1. The apparatus has at least three distinct slits.
2. The world also shows ordinary second-order interference. At some pixel there are two nonempty disjoint groups of slits X and Y whose joint pattern is not the sum of their separate patterns, so I2(X, Y) is not zero.

So irreducible three-path interference cannot appear without ordinary two-path interference. The two interfering groups need not be single slits. In the toy world `w3`, no two single slits interfere at all, but the group {0,1} interferes with slit 2.

## How it follows from the hypothesis

1. **Splitting identity.** For any A, B, C and any pixel o: I3(A,B,C) = I2(A∪B, C) − I2(A, C) − I2(B, C). This holds as an algebraic identity (`I3_split`).
2. **Empty groups never interfere.** Every emitted particle is absorbed when all slits are closed (`blocked`). It follows that I2(∅, Y) = I2(X, ∅) = 0 and that I3 is 0 whenever one of A, B, C is empty (`I2_empty_left/right`, `I3_empty_A/B/C`).
3. **Three slits are needed.** By step 2, I3(A,B,C,o) ≠ 0 means A, B and C are all nonempty. Pick a ∈ A, b ∈ B and c ∈ C. Because the groups are pairwise disjoint, a, b and c are three distinct indices below nPaths, so nPaths ≥ 3 (`ne_of_disjoint_mem`, `three_paths`).
4. **Some pair interferes.** If I2(A∪B, C), I2(A, C) and I2(B, C) were all zero, step 1 would make I3 = 0, which is a contradiction. So one of them is nonzero. Each of these pairs is disjoint: A∪B is disjoint from C because A and B both are (`pair_interference`).
5. **The interfering groups are nonempty.** By step 2, a nonzero I2(X, Y) forces both X and Y to be nonempty (`I2_nonempty`). Steps 3 to 5 together give `main`.

## Why the hypothesis is needed

In the world `w0`, no particle is ever detected, so every I2 is zero and the Result fails (`needs`). This is not just a restatement of the hypothesis, because the converse is false. An ordinary quantum double-slit world (Born rule, equal amplitudes) has nonzero I2 and at least three slits are easy to provide, yet it has I3 = 0 on every disjoint triple. The Result is therefore a strictly weaker, physically testable consequence. If an experiment bounds all two-path interference at a pixel to zero, third-order interference at that pixel is ruled out too.

```lean
/-- Genuine third-order interference has two observable side effects: the apparatus
has at least three distinct slits, and some two nonempty disjoint groups of slits
show ordinary (second-order) interference at some detector pixel. -/
def Result (w : World) : Prop :=
  3 ≤ w.nPaths ∧
    ∃ (X Y : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ I2 w X Y o ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The result is the contrapositive of the first step of Sorkin's own hierarchy. It is an algebraic identity combined with the `blocked` modelling assumption.

**Match.** The English and `Result` say the same thing: at least three paths, plus two nonempty disjoint groups X and Y with I2(X,Y,o) ≠ 0. The extra remarks in the English (the w3 example, the converse failing in a Born-rule world, the experimental reading at a single pixel) are commentary and are correct. They do not add to the claim.

**From the wild part.** The proof never uses the wild content, namely that the Born rule fails. It uses only two things:
1. The identity I3(A,B,C) = I2(A∪B,C) − I2(A,C) − I2(B,C). This holds for any function on sets, because I3 is defined as a combination of I2 terms.
2. `prob ∅ = 0`. This is a modelling assumption, and it makes I2 and I3 vanish whenever one argument is empty. That gives nonempty groups, so three distinct slits.

So the statement is "a nonzero second finite difference forces a nonzero first difference." That is pure set-function algebra. It would hold for any real-valued function with f(∅)=0, quantum or not. The physics content of the hypothesis is never touched.

The "strictly weaker" argument does not help. Every quantum multi-slit setup already satisfies `Result`. The hypothesis is only used as "I3 ≠ 0" for its algebraic consequence. The "three slits needed" part is just as trivial: three pairwise disjoint nonempty sets need three distinct elements.

**Novelty.** Sorkin (1994) states the hierarchy directly. Each sum rule implies the next, so I2 = 0 everywhere implies I3 = 0 everywhere. `Result` is the contrapositive of this, made concrete at a single pixel. Surya & Wallden restate it: if the n-th level interference vanishes on all n-tuples, all higher levels vanish. Salgado and the 2013 no-signalling paper say the same.

Search run: "Sorkin quantum measure hierarchy if I2 vanishes then I3 vanishes higher order interference terms".

Sources:
- [Sorkin, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Salgado, gr-qc/9903015](https://ar5iv.arxiv.org/html/gr-qc/9903015)
- [Surya & Wallden, 0809.1951](https://ar5iv.labs.arxiv.org/html/0809.1951)
- [arXiv 0901.3675](https://arxiv.org/pdf/0901.3675)
- [Violation of no signaling in higher order quantum measure theories, 1308.6065](https://arxiv.org/pdf/1308.6065)
