# Third-order interference rules out every quadratic (decoherence-functional) model and needs at least three paths

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [010-third-order-interference-rules-out-every-quadratic-decoheren-try1.lean](010-third-order-interference-rules-out-every-quadratic-decoheren-try1.lean)

## Result

Call a world *quadratic* if there is a real kernel `K o i j` (one for each detector outcome `o` and each pair of paths `i, j`) such that, for every set `S` of open slits,

prob(S, o) = Σ_{i∈S} Σ_{j∈S} K o i j.

This form covers the Born rule for pure states (take K = Re(ψ̄_i ψ_j)), mixed states and density matrices (K = Re ρ_{ij}), any decoherence functional, and classical non-interfering statistics (K diagonal). The kernel need not be symmetric, positive or bounded.

**Result.** In any world with genuine third-order interference:
1. the experiment has at least 3 paths, and
2. no quadratic model reproduces its detection statistics. So no quantum state, pure or mixed, with any amplitude or density-matrix assignment to the paths can account for the data.

## How it follows from the hypothesis

1. **Splitting double sums.** If `X` and `Y` are disjoint, a double sum over `X ∪ Y` splits into its pieces over `X` and over `Y`, in the outer index (`s_left`) and in the inner index (`s_right`).
2. **Quadratic union rule.** Step 1 gives `q(X ∪ Y) = q(X) + q(Y) + s(X,Y) + s(Y,X)` for disjoint `X`, `Y` (`q_union`), where `q` is the quadratic measure and `s` is the cross term.
3. **Quadratic measures have no third-order term.** Apply step 2 to `(A ∪ B) ∪ C`, `A ∪ B`, `B ∪ C` and `A ∪ C`, and split the cross terms with step 1. All nine pair terms cancel, so Sorkin's `I3` is exactly 0 for every kernel (`q_I3`).
4. **The model fails.** Suppose a quadratic model existed. Rewriting every probability in `I3 w A B C o` with it turns the term into the expression of step 3, which is 0. That contradicts the hypothesis that `I3 ≠ 0`.
5. **Empty slit sets give no third-order term.** Using `prob ∅ = 0` (the `blocked` axiom), `I3` is 0 whenever any one of `A`, `B`, `C` is empty (`I3_empty_left/mid/right`). So the three interfering sets in the hypothesis are all nonempty.
6. **Counting paths.** `A`, `B`, `C` are pairwise disjoint and nonempty, so `|A ∪ B ∪ C| = |A| + |B| + |C| ≥ 3`. This union is a set of paths, so `nPaths ≥ 3`.

## Why the hypothesis is needed

Take the world `w0`, where nothing is ever detected. It is quadratic with `K = 0`, so the Result fails there (`needs`). More generally, every ordinary quantum or classical world is quadratic. The kinematic axioms (nonnegativity, blocking, subnormalization) cannot exclude a quadratic model by themselves. Only a nonzero third-order term does.

```lean
/-- The quadratic ("grade-2") measure built from a pair kernel `K`. -/
def quadMeasure (n : ℕ) (K : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, K i j

/-- The statistics come from some pair kernel per outcome: Born rule for pure or
mixed states, decoherence functionals, classical statistics, ... -/
def QuadraticModel (w : World) : Prop :=
  ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ S o, w.prob S o = quadMeasure w.nPaths (K o) S

def Result (w : World) : Prop :=
  3 ≤ w.nPaths ∧ ¬ QuadraticModel w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result. Result says nPaths ≥ 3 and that no quadratic kernel model reproduces the data. The English claims the same two things. Saying that the kernel model covers the Born rule (pure or mixed) and decoherence functionals is fair, since K = Re(ψ̄ᵢψⱼ) or K = Re ρᵢⱼ gives exactly |Σψ|² or the density-matrix probability. It goes slightly too far when it says "no quantum state can account for the data": that only holds inside this one way of modelling paths. It is a small overreach, not a mismatch.
- **FROM_WILD:** The hypothesis gets used, but only because it is a restatement. The core step is the lemma that a quadratic measure always gives I3 = 0. That is Sorkin's 1994 definition of the grade-2 hierarchy: a quantum measure is a set function with I3 = 0, and a quadratic (Born or decoherence-functional) measure meets that condition. So Result is just the contrapositive of a known fact. In words, "irreducible to pairs" leads to "not a pair-kernel model", which is really one definition unpacked into another. The nPaths ≥ 3 part follows from the `blocked` modelling axiom (I3 vanishes when any of the three sets is empty) plus counting, so it does not rest on the wild part either. Nothing in Result depends on third-order interference actually occurring in nature. You cannot learn anything physical from it that you could not read straight off Sorkin's definition.
- **NOVELTY:** Search "Sorkin quantum measure grade-2 additivity third-order interference term vanishes Born rule". The fact that the Born rule and quadratic measures satisfy I3 = 0 is standard, and Sorkin 1994 is the original source. Later papers restate it: they define grade-k as I_{k+1} = 0 and show quantum mechanics makes every term above second order vanish.
- **Verdict:** Do not keep it. It is a correct formalisation of a definitional tautology that is already well known.
- Sources:
  - [Sorkin, gr-qc/9401003](https://ar5iv.labs.arxiv.org/html/gr-qc/9401003)
  - [arXiv:1308.6065](https://arxiv.org/pdf/1308.6065)
  - [arXiv:1909.07265](https://arxiv.org/pdf/1909.07265)
  - [arXiv:1810.08221](https://arxiv.org/pdf/1810.08221)
  - [arXiv:2607.23745](https://arxiv.org/pdf/2607.23745)
