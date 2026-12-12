# Third-order interference needs at least two different interfering pairs at the same detector

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [010-third-order-interference-needs-at-least-two-different-interf-try2.lean](010-third-order-interference-needs-at-least-two-different-interf-try2.lean)

## Result

Suppose a multi-slit world shows genuine third-order (Sorkin) interference. Then at a single detector outcome there are two different unordered pairs of disjoint slit sets, {X, Y} and {X', Y'}, and each pair shows ordinary two-path interference: I2(X,Y,o) ≠ 0 and I2(X',Y',o) ≠ 0.

So a third-order signal cannot come from just one interfering pair of beam groups. A setup where exactly one pair of beams interferes and every other combination adds classically can never violate Sorkin's three-slit sum rule. Any third-order signal must show up as non-classicality in at least two separate pairs, all at the same detector pixel.

## How it follows from the hypothesis

1. The hypothesis gives disjoint path sets A, B, C and an outcome o with I3(A,B,C,o) ≠ 0.
2. A and B are not empty. If A = ∅, the `blocked` axiom (prob ∅ = 0) together with ∅ ∪ X = X makes I3 vanish term by term. The same argument works for B. So we can pick paths a ∈ A and b ∈ B. Disjointness then gives a ∉ B, a ∉ C and b ∉ C. From these we get A ≠ B, A ≠ C, B ≠ C and A ∪ B ≠ B.
3. The third-order term can be written in terms of second-order terms in three ways. Each way leaves out a different pair:
   - (E1) I3 = I2(A∪B, C) − I2(A,C) − I2(B,C)
   - (E2) I3 = I2(A∪C, B) − I2(A,B) − I2(B,C)
   - (E3) I3 = I2(A, B∪C) − I2(A,B) − I2(A,C)
4. Split into cases on which of I2(A,B), I2(A,C), I2(B,C) vanish:
   - **Two or three are nonzero.** Two of the singleton pairs already work.
   - **Exactly one is nonzero.** The identity that leaves that pair out turns a composite term into I3 ≠ 0:
     - only (B,C) nonzero: E3 makes (A, B∪C) a second pair;
     - only (A,B) nonzero: E1 makes (A∪B, C) a second pair;
     - only (A,C) nonzero: E2 makes (A∪C, B) a second pair.
   - **All three vanish.** E1 and E2 both give I2(A∪B, C) = I2(A∪C, B) = I3 ≠ 0.
5. The inequalities from step 2 show that the two pairs in each case are different as unordered pairs. Disjointness of the composite pairs comes from the disjointness of A, B and C.

## Why the hypothesis is needed

In the world where no particle is ever detected, every I2 is zero, so Result fails. More generally, Result is a strong claim. It fails in any world where only one pair of beam groups interferes, for example a two-slit experiment. Steps 3 and 4 show that a nonzero I3 is exactly what rules out putting all the interference into one pair: whichever single pair you try, one of the three identities leaves it out and still has to produce I3 ≠ 0.

```lean
/-- Two different unordered pairs of disjoint path sets both show ordinary
two-path interference at the same detector outcome. -/
def Result (w : World) : Prop :=
  ∃ (X Y X' Y' : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint X Y ∧ Disjoint X' Y' ∧
    ¬ (X = X' ∧ Y = Y') ∧ ¬ (X = Y' ∧ Y = X') ∧
    I2 w X Y o ≠ 0 ∧ I2 w X' Y' o ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English headline matches Result: two unordered pairs of disjoint slit sets, different from each other, both with I2 ≠ 0 at the same outcome o. The "different" condition is coded as excluding both (X,Y) = (X',Y') and the swap. The extra remarks also hold. "One interfering pair cannot violate the sum rule" is just the contrapositive. A two-slit world does fail Result, because any pair involving ∅ gives I2 = 0 by `blocked`. Nothing in the English goes beyond Result.
- **FROM_WILD:** NO. The argument is pure inclusion–exclusion algebra on any real set function with prob(∅) = 0. The three identities E1, E2 and E3 rewrite I3 as sums and differences of I2 terms, and the case split follows from them. No physics is used. The Born rule, the post-quantum claim and the measure theory never enter. Only the axiom prob(∅) = 0 does, and it is there just to rule out empty sets. "I3 ≠ 0" is used only as "some algebraic combination is nonzero," so the theorem holds for any non-additive set function. It says nothing about nature. It is a light strengthening of the contrapositive of Sorkin's own hierarchy result: if I_k vanishes everywhere, then I_{k+1} vanishes too. Equivalently, I3 ≠ 0 forces I2 ≠ 0 somewhere. Going from "one nonzero I2" to "two different nonzero I2 pairs" is a few lines of algebra and adds no physical content. Physically it is also nearly empty. Any real three-slit setup that could show I3 ≠ 0 already has pervasive two-path interference among many pairs, so the conclusion cannot be falsified in practice.
- **NOVELTY:** The underlying fact is known from Sorkin's hierarchy (Sorkin 1994, gr-qc/9401003). I did not find the exact "two different pairs" wording stated anywhere, but it is a trivial corollary of the hierarchy identities. Verdict: not worth keeping.
- **Search:** "Sorkin hierarchy I_k = 0 implies I_{k+1} = 0 third-order interference implies second-order".
- **Sources:**
  - [Barnum et al., Three Slit Experiments and the Structure of Quantum Theory (0909.4787)](https://ar5iv.labs.arxiv.org/html/0909.4787)
  - [arXiv 1508.03253](https://arxiv.org/pdf/1508.03253v2)
  - [Super quantum probabilities and three-slit experiments (1303.3986)](https://arxiv.org/pdf/1303.3986)
  - [arXiv 1704.05106](https://arxiv.org/abs/1704.05106v1)
  - [Sorkin, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
