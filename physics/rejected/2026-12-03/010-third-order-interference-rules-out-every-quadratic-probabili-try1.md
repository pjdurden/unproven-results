# Third-order interference rules out every quadratic probability rule, including any quantum state and measurement

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [010-third-order-interference-rules-out-every-quadratic-probabili-try1.lean](010-third-order-interference-rules-out-every-quadratic-probabili-try1.lean)

## Result

Call a set of detection statistics "quadratic" if, for each detector outcome o, some real kernel K_o(i, j) on pairs of paths gives

prob(S, o) = Σ_{i∈S} Σ_{j∈S} K_o(i, j)  for every set S of open slits.

Sorkin calls such a K a decoherence functional. Every quantum description has this form:
- **Pure state:** with amplitudes ψ, the Born rule |Σ_{i∈S} ψ_i|² gives K_o(i, j) = Re(conj ψ_i ψ_j).
- **Mixed state with a measurement (POVM):** K_o(i, j) = Re Tr(ρ E_o restricted to paths i, j).
- **Real-amplitude and classical-stochastic models** also have this form. So does any K at all, including kernels that are not positive and not symmetric.

**Result:** in a world with genuine third-order interference, no such kernel exists. No quantum state, measurement or decoherence functional of any kind can reproduce the statistics, whatever the number of paths, outcomes or kernel values.

## How it follows from the hypothesis

1. Define the bilinear pairing bil_f(S, T) = Σ_{i∈S} Σ_{j∈T} f(i, j). A quadratic world has prob(S, o) = bil_{K_o}(S, S).
2. `bil_union_left` and `bil_union_right`: the pairing is additive in each slot over disjoint unions (`Finset.sum_union`).
3. `quad_union`: for disjoint S and T, bil(S∪T, S∪T) = bil(S,S) + bil(T,T) + bil(S,T) + bil(T,S). Two-path interference is the cross term.
4. Suppose the hypothesis supplies disjoint A, B, C and an outcome o with I3 ≠ 0. Suppose also, for contradiction, that a kernel K exists. Rewrite all seven probabilities in I3 as bil_{K_o}(S, S).
5. A∪B and C are disjoint. Expand bil over (A∪B)∪C, A∪B, B∪C and A∪C with step 3. Split the leftover cross terms bil(A∪B, C) and bil(C, A∪B) with step 2.
6. The diagonal terms appear with coefficients +1−2+1 = 0, and each cross term with +1−1 = 0. So I3 = 0, which contradicts the hypothesis.

## Why the hypothesis is needed

The result fails whenever the statistics do come from a kernel. The witness is `w0`, the world where nothing is ever detected, with K = 0. More generally, every two-slit or many-slit Born-rule world is a counterexample. Only a nonzero third-order term rules out every quadratic description.

```lean
/-- The bilinear pairing of two path sets under a kernel `f` on pairs of paths. -/
def bil {n : ℕ} (f : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, f i j

/-- No quadratic (decoherence-functional) model reproduces the detection statistics:
there is no real kernel `K o i j` with `prob S o = ∑_{i∈S} ∑_{j∈S} K o i j`.
Born-rule pure states, mixed states with any POVM, and real-amplitude models are all
of this form. -/
def Result (w : World) : Prop :=
  ¬ ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
      ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** In Lean, Result says only one thing: no real kernel K_o(i,j) gives prob(S,o) = Σ_{i,j∈S} K_o(i,j). The English headline goes further. It says the result rules out "any quantum state and measurement" and that "no quantum state, measurement or decoherence functional of any kind can reproduce the statistics." That depends on physics claims that were never formalized: that Born-rule pure states, mixed states with POVMs, and real-amplitude models all reduce to this kernel form. Some of those reductions are themselves debatable. The formula K_o = Re Tr(ρE_o restricted to i,j) assumes the state for each slit configuration is a fixed ρ cut down to the open slits. arXiv 1308.6065 argues that non-classical paths give I3 ≠ 0 even in standard quantum theory. The English claims more than Result proves, so the answer is NO.
- **FROM_WILD:** Result is the contrapositive of a fact that has been known since Sorkin 1994: any measure that comes from a bilinear form (a decoherence functional) has I3 = 0. That is Sorkin's definition of a "level-2" (quantum) measure theory. The proof is ordinary bookkeeping that expands bilinear sums over disjoint unions. The hypothesis is only "I3 ≠ 0," and Result is just "not level-2" restated, so the theorem is essentially "quadratic ⇒ I3 = 0" read backwards. Nothing new about the physical premise is learned. It follows from known mathematics and is close to a restatement of the definition. The answer is NO.
- **NOVELTY:** This is the defining property of Sorkin's hierarchy (gr-qc/9401003). Later work repeats it: Barnum–Müller–Ududec, Ududec–Barnum–Emerson, and Dowker et al. on level-2 quantum measure theory, where "level 2 ⇔ no third-order interference." I ran one search, "Sorkin quantum measure decoherence functional implies third-order interference I3 vanishes." It confirmed the result is standard but did not return a step-by-step derivation.
- **Verdict:** Not worth keeping. It is a correct textbook contrapositive, and the English oversells it.

Sources:
- [Third-order interference and … (arXiv 1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Three-slit experiments and quantum nonlocality (arXiv 1104.0091)](https://arxiv.org/pdf/1104.0091)
- [Ududec–Barnum–Emerson (0909.4787)](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [A Generalized Quantum Theory (arXiv 1402.0159)](https://arxiv.org/pdf/1402.0159)
- [Violation of no signaling in higher order quantum measure theories (arXiv 1308.6065)](https://arxiv.org/pdf/1308.6065)
- [arXiv 1303.3986](https://www.arxiv.org/pdf/1303.3986)
- [arXiv 0912.0203](https://arxiv.org/pdf/0912.0203)
- [AMP 2012/156573](https://emis.univie.ac.at/journals/HOA/AMP/Volume2012/156573.pdf)
- [Sorkin 1994, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
