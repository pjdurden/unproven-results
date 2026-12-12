# Third-order interference forces ordinary two-path interference at least one third as strong at the same pixel

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [010-third-order-interference-forces-ordinary-two-path-interferen-try2.lean](010-third-order-interference-forces-ordinary-two-path-interferen-try2.lean)

## Result
Suppose a multi-slit world shows genuine third-order interference. Then some detector pixel `o` and some pair of disjoint slit sets `A`, `B` satisfy two things:
- the ordinary two-path interference term `I2(A,B)` at `o` is nonzero;
- this one term bounds every third-order term at the same pixel to within a factor of 3. For all pairwise disjoint slit sets `A'`, `B'`, `C'`, we have `|I3(A',B',C')| ≤ 3·|I2(A,B)|`.

In physical terms, three-path interference cannot happen on its own. The pixel where it shows up must also show two-path interference, and the strongest pairwise term there is at least a third as large as the biggest three-path term. A theory that allows Sorkin-type corrections therefore cannot have them dominate ordinary interference by more than a factor of 3 at any pixel. That bounds the ratio between third-order and second-order interference that three-slit experiments measure.

## How it follows from the hypothesis
1. **Identity (`I3_eq`).** For any slit sets and any pixel, `I3(A,B,C) = I2(A∪B, C) − I2(A,C) − I2(B,C)`. Expanding both sides gives the same expression, so `ring` closes it.
2. **A strongest two-path term exists (`exists_max`).** Fix a pixel `o`. There are finitely many pairs of disjoint slit sets, and the pair `(∅, ∅)` is one of them. So some disjoint pair `(A₀, B₀)` makes `|I2(·,·,o)|` as large as possible.
3. **Factor-3 bound (`bound`).** Take `A, B, C` pairwise disjoint. Then `A∪B` is disjoint from `C`, so all three `I2` terms in step 1 are terms between disjoint sets. Each one lies in `[−M, M]`, where `M = |I2(A₀,B₀,o)|`. So `|I3(A,B,C,o)| ≤ 3M`.
4. **Using the hypothesis (`main`).** The hypothesis gives pairwise disjoint `A, B, C` and a pixel `o` with `I3 ≠ 0`. Pick the maximiser from step 2 at that pixel. Step 3 bounds every third-order term at `o` by `3M`. If `M` were 0, step 3 would force `|I3(A,B,C,o)| ≤ 0`, so `I3 = 0`, which contradicts the hypothesis. So `I2(A₀,B₀,o) ≠ 0`.

## Why the hypothesis is needed
In the world `w0`, where nothing is ever detected, every two-path term is 0. So no pair `A, B` gives a nonzero `I2`, and Result fails (`needs`). The bound in step 3 holds in every world. The only thing that makes the two-path term nonzero is the third-order interference itself.

```lean
/-- At some detector pixel there is a nonzero two-path interference term between
disjoint slit sets that bounds, up to a factor 3, every third-order interference
term at that pixel. -/
def Result (w : World) : Prop :=
  ∃ (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut), Disjoint A B ∧ I2 w A B o ≠ 0 ∧
    ∀ A' B' C' : Finset (Fin w.nPaths), Disjoint A' B' → Disjoint B' C' → Disjoint A' C' →
      |I3 w A' B' C' o| ≤ 3 * |I2 w A B o|
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The first paragraph of the English statement matches Result. The physics reading goes further than Result does, in three ways:
  - The English talks about "the strongest pairwise term", but Result only says *some* disjoint pair exists.
  - In Result, the factor-3 bound uses a pairwise term maximised over *all* disjoint slit-set pairs at that pixel. That includes compound pairs like (A∪B, C). Experiments define the ratio differently: they normalise by specific single-slit-pair terms or similar quantities (e.g. Sinha et al.'s κ). So "bounds the ratio between third-order and second-order interference that three-slit experiments measure" is not what Result says.
  - "Sorkin-type corrections cannot dominate ordinary interference by more than a factor of 3" is presented as a constraint on theories. It is only an algebraic fact about the bookkeeping, and it holds in every world, so it constrains no theory.
- **FROM_WILD.** The factor-3 bound comes from the identity I3(A,B,C) = I2(A∪B,C) − I2(A,C) − I2(B,C) plus the triangle inequality and taking a maximum over a finite set. The write-up itself admits it "holds in every world". The hypothesis does only one job: it rules out "all I2 are zero". But I3 is a sum of I2 terms, so I3 ≠ 0 trivially forces some I2 ≠ 0. That is a contrapositive of the definitions. Nothing here uses the physics of the wild claim (that the Born rule fails). Physically the result is empty: second-order interference already exists in quantum theory, so the conclusion says nothing new. The `needs` world w0 detects nothing at all, so it is a degenerate counterexample.
- **NOVELTY.** My search did not turn up the recursive identity explicitly. The sources I found ([1103.0638](https://ar5iv.arxiv.org/html/1103.0638), [0912.0203](https://arxiv.org/pdf/0912.0203), [gr-qc/9903015](https://www.arxiv.org/pdf/gr-qc/9903015), [0909.4787](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf), [1308.6065](https://arxiv.org/pdf/1308.6065)) define each Ik directly from probabilities. Three things still make me call it known:
  - I believe Sorkin's 1994 paper ([gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)) states the recursion I_{n+1} in terms of I_n, which is how the hierarchy is built. I'm recalling this from memory; I did not fetch the paper to check.
  - The sources above do state the related fact "I2 = 0 ⇒ I3 = 0".
  - Once the identity is known, the factor-3 bound is a trivial corollary.
- **Verdict:** discard.
