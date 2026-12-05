# Genuine three-path interference rules out every pairwise (decoherence-functional) model of the statistics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [010-genuine-three-path-interference-rules-out-every-pairwise-dec-try1.lean](010-genuine-three-path-interference-rules-out-every-pairwise-dec-try1.lean)

## Result
Suppose a multi-slit world has genuine third-order interference. Then its detection statistics have no pairwise model of any kind. No real-valued path-pair kernel `D i j o` exists such that, for every set S of open slits and every outcome o,

prob(S, o) = Σ_{i ∈ S} Σ_{j ∈ S} D(i, j, o).

This form covers every theory in which probabilities are built only from contributions of pairs of paths:
- the Born rule with pure states, using D(i, j, o) = Re(conj ψ_i(o) ψ_j(o));
- mixed states and density matrices;
- real and quaternionic amplitudes;
- classical incoherent mixtures, where D is diagonal;
- any Sorkin decoherence functional, even one that is not positive.

So the hypothesis does more than break the squared-amplitude rule. It excludes this whole class of theories at once, whatever state space or amplitude field they use.

## How it follows from the hypothesis
1. The hypothesis gives mutually disjoint slit sets A, B, C and an outcome o with I3(A, B, C, o) ≠ 0. Suppose, for contradiction, that a kernel D represents the statistics.
2. Use D to rewrite each of the seven probabilities in I3 as a double sum over the corresponding union of slit sets.
3. Disjointness of A, B and C gives disjointness of A ∪ B from C. Split every double sum over a disjoint union into its pieces, in both the outer and the inner index (`Finset.sum_union`, `Finset.sum_add_distrib`). After this, every term is a block sum Σ_{i∈X} Σ_{j∈Y} D with X, Y ∈ {A, B, C}.
4. Now each block appears in the alternating sum of I3 with net coefficient zero. Diagonal blocks (X = Y) appear in one triple, two pairs and one single, giving 1 − 2 + 1 = 0. Off-diagonal blocks appear in the triple and in exactly one pair, giving 1 − 1 = 0. So I3 = 0 (`ring`), which contradicts step 1.

## Why the hypothesis is needed
In the world `w0` nothing is ever detected, and the kernel D ≡ 0 represents it exactly. So the Result fails there, and it cannot be proved without some assumption that rules out pairwise models. Only the nonzero third-order term in the hypothesis does that.

```lean
/-- A pairwise (grade-2, decoherence-functional) model of the statistics: every
detection probability is a sum of contributions from ordered pairs of open paths. -/
def PairwiseModel (w : World) (D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ) : Prop :=
  ∀ S o, w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- No pairwise model (Born rule, density matrices, real/quaternionic amplitudes,
classical mixtures, any decoherence functional) reproduces the statistics. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ, PairwiseModel w D
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claim says the same thing as `Result`: there is no real kernel D with prob(S,o) = Σ_{i,j∈S} D(i,j,o). The bullet list of theories this covers (Born rule, density matrices, real or quaternionic amplitudes, classical mixtures, decoherence functionals) is commentary rather than formal content, but each item does fit the pairwise form. The "Why the hypothesis is needed" section is accurate: `w0` with D ≡ 0 shows `Result` is not provable with no assumption. I found no overclaim beyond rhetoric like "whatever state space."

**FROM_WILD: NO.** This result is the contrapositive of the definition of Sorkin's hierarchy, not something new about the hypothesis.
- Sorkin's 1994 paper defines a grade-2 (quantum) measure as one with I₃ = 0. It is standard that measures built from a decoherence functional, D(A,A) or a sum of pair terms, satisfy I₃ = 0. The proof in the claim (each block's coefficients sum to 1 − 2 + 1 = 0 or 1 − 1 = 0) is that textbook calculation.
- On a finite set of paths, with `blocked` giving prob(∅) = 0, the converse also holds. If I₃ vanishes on all disjoint triples, then μ(S) = Σ_i μ({i}) + Σ_{i<j} I₂(i,j), which gives a symmetric pairwise D. So for every outcome, "has a pairwise model" is equivalent to "I₃ = 0 on all disjoint triples," and `Result` is close to a restatement of `Hypothesis` in other words.
- The hypothesis is used only through its definitional content (I₃ ≠ 0). Nothing new about post-quantum physics follows. The "If true" consequence in the hypothesis (post-quantum correlations, generalised measure theory) is not reached at all.

**NOVELTY: KNOWN.** I ran one search: "Sorkin quantum measure grade-2 additivity third-order interference I3 = 0 decoherence functional". Sources:
- [Sorkin, Quantum Mechanics as Quantum Measure Theory (gr-qc/9401003)](https://arxiv.org/pdf/gr-qc/9401003): defines the hierarchy, with grade-k meaning I_{k+1} = 0 and quantum mechanics at grade 2.
- [Gudder, quantum measure theory notes](https://iulg.sitehost.iu.edu/qliqc/QMT.pdf) and [Gudder, finite quantum measure spaces](https://iulg.sitehost.iu.edu/qliqc/finiteQMS.pdf): show that μ(A) = D(A,A) from any decoherence functional is a q-measure (grade-2 additive). The second source gives the pair-kernel form on finite spaces.
- [Gudder (De Gruyter)](https://www.degruyterbrill.com/document/doi/10.2478/s12175-010-0040-8/pdf): Gudder's proof that D(A,A) is grade-2 additive.
- [Three-slit experiments and quantum nonlocality (1104.0091)](https://arxiv.org/pdf/1104.0091) and [Violation of no signaling in higher order quantum measure theories (1308.6065)](https://arxiv.org/pdf/1308.6065): later work that takes I₃ ≠ 0 ⇔ beyond grade 2 as given.
- [Sinha et al., 1007.4193](https://arxiv.org/abs/1007.4193): the three-slit experiment that tests for I₃ ≠ 0, which presupposes this equivalence.

**Verdict:** not worth keeping. The result is a correct formalisation of a definitional equivalence that has been known since 1994.
