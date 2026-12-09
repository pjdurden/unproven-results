# Third-order interference forces ordinary two-path interference and at least three slits

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [010-third-order-interference-forces-ordinary-two-path-interferen-try2.lean](010-third-order-interference-forces-ordinary-two-path-interferen-try2.lean)

## Result
Take any multi-slit experiment that shows genuine third-order interference. Two things follow:

1. It has at least three slits.
2. It also shows ordinary second-order interference. That is, there are two nonempty, disjoint sets of slits A and B and a detector pixel o where the probability with both open is not the sum of the separate probabilities: P(A ∪ B, o) ≠ P(A, o) + P(B, o).

So a nonzero third-order signal cannot appear in an otherwise classical world, where probabilities simply add. Any experiment that sees the third-order signal must also see a nonzero two-path interference signal between nonempty slit sets.

## How it follows from the hypothesis
1. **Each of the three slit sets must be nonempty.** If A, B or C is empty, the third-order term I3 collapses to zero. Unions with ∅ simplify, the seven terms cancel in pairs, and the remaining term is P(∅, o), which is 0 by the `blocked` field. Since the hypothesis says I3(A, B, C, o) ≠ 0, all of A, B and C are nonempty.
2. **There are at least three slits.** Pick a ∈ A, b ∈ B and c ∈ C. Because the sets are pairwise disjoint, these slits are pairwise distinct. So {a, b, c} has 3 elements, and it fits inside Fin nPaths, which gives 3 ≤ nPaths.
3. **I3 splits into three two-path terms.** As an identity in the probabilities:
   I3(A, B, C) = I2(A ∪ B, C) − I2(A, C) − I2(B, C).
4. **One of those two-path terms is nonzero.** Since I3 ≠ 0, at least one of the three terms on the right is nonzero. Each is a two-path term between nonempty, disjoint slit sets:
   - A ∪ B and C are disjoint by `disjoint_union_left`.
   - A and C are disjoint by hypothesis.
   - B and C are disjoint by hypothesis.
   
   Nonemptiness of all the sets comes from step 1.

## Why the hypothesis is needed
In the world `w0` nothing is ever detected, so every second-order term vanishes and the Result fails there. More generally, any classical additive world (P(S, o) = Σ_{i∈S} q(i, o)) has no two-path interference, so the Result fails in all of them. The claim is therefore a real constraint, and here it is supplied by the hypothesis I3 ≠ 0 together with the `blocked` field.

```lean
/-- Ordinary (second-order) interference between two nonempty disjoint sets of slits
at some detector pixel. -/
def PairInterference (w : World) : Prop :=
  ∃ (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ I2 w A B o ≠ 0

def Result (w : World) : Prop := 3 ≤ w.nPaths ∧ PairInterference w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: at least three slits, plus a nonzero I2 at some pixel for two nonempty, disjoint slit sets. The line "cannot appear in an otherwise classical world" is just an informal way of saying the same thing. It claims nothing more.
- **FROM_WILD: NO.** The Result does not depend on what makes the hypothesis wild. It depends on one algebraic identity that holds for any function on sets: I3(A,B,C) = I2(A∪B,C) − I2(A,C) − I2(B,C). It also uses the modelling field `blocked` (P(∅)=0) to rule out empty sets. Nothing physical is involved: no Born-rule violation, no post-quantum structure, not even `nonneg` or `subnormalized`. The core statement, I3 ≠ 0 ⇒ some I2 ≠ 0, is the contrapositive of Sorkin's standard hierarchy lemma, which says that if I_k vanishes then I_{k+1} vanishes. In words: classical theories (I2=0) have no third-order term. This is the opening structural fact of the 1994 paper the hypothesis cites. So the hypothesis is only used to feed in the premise "I3 ≠ 0", and the rest is bookkeeping. The extra conclusion "3 ≤ nPaths" is trivial counting: three disjoint nonempty sets need three elements.
- **What a skeptic would say.** The theorem restates the setup, it doesn't discover anything. If third-order interference were really observed, nobody would doubt that ordinary interference is also there. Quantum mechanics already has I2 ≠ 0 everywhere. So in physics terms the conclusion is empty.
- **NOVELTY: KNOWN.** Sorkin 1994 (gr-qc/9401003) defines the hierarchy and shows that I_n = 0 implies I_{n+1} = 0. Later papers restate the same inductive identity explicitly.
- **Verdict:** Don't keep it.
- **Search:** "Sorkin quantum measure hierarchy I_n = 0 implies I_{n+1} = 0 interference".

Sources:
- [Chryssomalakos & Durdevich, Higher Order Measures (quant-ph/0309092)](https://www.arxiv.org/pdf/quant-ph/0309092)
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://arxiv.org/abs/gr-qc/9401003)
- [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Density cubes and higher-order interference theories (1308.2822)](https://arxiv.org/pdf/1308.2822)
- [Five-path interferometer test (1508.03253)](https://arxiv.org/pdf/1508.03253v2)
