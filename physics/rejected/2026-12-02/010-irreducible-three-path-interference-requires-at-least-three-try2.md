# Irreducible three-path interference requires at least three paths and ordinary two-path interference

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [010-irreducible-three-path-interference-requires-at-least-three-try2.lean](010-irreducible-three-path-interference-requires-at-least-three-try2.lean)

## Result
Suppose a multi-slit world shows genuine third-order interference: Sorkin's term I3 is nonzero for some three mutually disjoint sets of paths at some detector pixel. Then two things follow:

1. The apparatus has at least 3 distinct paths.
2. The world also shows ordinary second-order interference. There are two nonempty, disjoint sets of paths A and B and a pixel o where opening both gives a detection probability different from the sum of the two single-set probabilities (I2(A,B,o) ≠ 0).

So third-order interference cannot occur in a world whose paths combine classically (additively). The interference hierarchy is nested: the third rung cannot be reached without the second. Each witness is a genuine experimental configuration, so it can be tested.

## How it follows from the hypothesis
1. **Decomposition identity** (`I3_eq_I2`). For any path sets: I3(A,B,C) = I2(A∪B, C) − I2(A, C) − I2(B, C). This is pure algebra on the seven probabilities.
2. **No empty slot** (`I3_ne_A`, `I3_ne_B`, `I3_ne_C`). If any of A, B, C is empty, the `blocked` axiom (prob ∅ = 0) and the cancellations make I3 = 0. So a nonzero I3 forces all three sets to be nonempty.
3. **Counting paths** (`three_le`). Take a ∈ A, b ∈ B, c ∈ C. Because A, B and C are pairwise disjoint, a, b and c are pairwise distinct elements of `Fin nPaths`. Three distinct naturals below nPaths force 3 ≤ nPaths.
4. **Some pair interferes** (`main`). By step 1, if I2(A∪B,C), I2(A,C) and I2(B,C) were all zero, I3 would be zero. So one of them is nonzero. Each of these is a pair of nonempty sets (by step 2) that are disjoint (by the hypothesis, using `disjoint_union_left` for A∪B and C). That pair is the witness.

## Why the hypothesis is needed
Take a classical world with 3 paths and one pixel, where the detection probability is (number of open slits)/3. It has 3 paths and nonzero, properly subnormalized detection rates. But the probability is additive over disjoint path sets, so every I2 term vanishes. The Result fails there (`needs`). The converse does not hold either: two-slit quantum interference gives I2 ≠ 0 with I3 = 0. So the Result is strictly weaker than the hypothesis but not trivial.

```lean
/-- Irreducible three-path interference forces at least three distinct paths and
ordinary two-path interference: some two nonempty disjoint path sets `A`, `B` have
a nonzero second-order term at some detector pixel. -/
def Result (w : World) : Prop :=
  3 ≤ w.nPaths ∧ ∃ (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ I2 w A B o ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and its two numbered conclusions say exactly what `Result` says: 3 ≤ nPaths, plus some nonempty, disjoint A and B with I2(A,B,o) ≠ 0 at some pixel. The other remarks don't add anything new. "Third-order interference cannot occur in an additive world" is just the contrapositive. "Strictly weaker" and "each witness is a testable configuration" describe the result rather than claim more. Small nitpick: calling the third rung "unreachable without the second" adds nothing, because that is the same statement as the Result.
- **FROM_WILD: NO.** The Result is the contrapositive of a finite-difference identity: I3(A,B,C) = I2(A∪B,C) − I2(A,C) − I2(B,C). This holds for any set function μ with μ(∅) = 0. It is the standard fact that if all I_n vanish, then all I_{n+1} vanish, which is how Sorkin's hierarchy is built. The proof uses the hypothesis only as "some alternating sum of seven real numbers is nonzero," and the `blocked` modelling axiom does the rest. Nothing physical is used: not post-Born probability, not a failure of the squared-amplitude rule. The same theorem holds for any real-valued function on subsets that vanishes on ∅, quantum or not. The bound 3 ≤ nPaths is trivial counting: three pairwise disjoint nonempty sets need three distinct elements. So the "wild" part of the hypothesis only appears as a nonzero-number premise. This is an algebraic tautology about Möbius/inclusion–exclusion differences, not a consequence of genuine third-order interference.
- **NOVELTY: KNOWN.** Sorkin's 1994 paper sets up the sum rules as a nested chain, where each rule implies the next. That is exactly this statement, contrapositive form included. Later literature treats the nesting as standard (e.g., Sinha et al. 2009/2010, and the density-cube and higher-order-theory papers). I searched for "Sorkin quantum measure hierarchy I_n = 0 implies I_{n+1} = 0 third-order interference". The search summary didn't surface the explicit proof, but it confirmed the nested hierarchy.
- **Verdict:** not worth keeping. It is a correct but trivial restatement of the known nesting of Sorkin's hierarchy. It also doesn't touch the open experimental question of whether I3 ≠ 0 in nature.

Sources:
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://ar5iv.arxiv.org/html/gr-qc/9401003)
- [Three Slit Experiments and the Structure of Quantum Theory (0909.4787)](https://arxiv.org/pdf/0909.4787)
- [Density cubes and higher-order interference theories (1308.2822)](https://arxiv.org/pdf/1308.2822)
- [Salgado, gr-qc/9903015](https://www.arxiv.org/pdf/gr-qc/9903015)
- [Many-particle interference to test Born's rule (1810.08221)](https://ar5iv.labs.arxiv.org/html/1810.08221)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
