# Genuine three-path interference rules out every quadratic (decoherence-functional) model of the statistics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [010-genuine-three-path-interference-rules-out-every-quadratic-de-try1.lean](010-genuine-three-path-interference-rules-out-every-quadratic-de-try1.lean)

## Result

Suppose a multi-slit world shows genuine third-order interference. Then no real kernel `D o i j` can reproduce its detection statistics as a quadratic form over the open slits:

  prob(S, o) = Σ_{i∈S} Σ_{j∈S} D_o(i, j)  for every slit configuration S and every outcome o.

Quantum theory is a special case of this form. It covers pure and mixed states and any measurement (POVM). For a state ρ, an effect E_o and path components ψ_i, prob(S, o) = Σ_{i,j∈S} Re Tr(E_o |ψ_i⟩⟨ψ_j|). The form also covers classical-plus-interference models and every real decoherence functional of quantum measure theory. So under the hypothesis, no density matrix, measurement or choice of path amplitudes can fit the detection data, even when all of them can be chosen freely.

## How it follows from the hypothesis

1. From the hypothesis, take mutually disjoint slit sets A, B, C and an outcome o with I3(A, B, C, o) ≠ 0.
2. Assume, for contradiction, that a kernel D reproduces `prob`. Replace each of the seven probabilities in I3 by its double sum Σ_{i∈S} Σ_{j∈S} D_o(i, j).
3. A ∪ B is disjoint from C, and A, B, C are pairwise disjoint. So each sum over a union splits into two sums (`Finset.sum_union`), for both the outer and the inner index.
4. Distribute the split inner sums over the outer sums (`Finset.sum_add_distrib`). Each of the seven terms is now a linear combination of the nine block sums Σ_{i∈X} Σ_{j∈Y} D_o(i, j), with X, Y ∈ {A, B, C}.
5. In the alternating combination that defines I3, every block sum has total coefficient zero, so I3 = 0 (`ring`). This contradicts step 1.

## Why the hypothesis is needed

Without the hypothesis the result fails. In the dark world `w0` nothing is ever detected, and the zero kernel D = 0 reproduces its statistics exactly. So `w0` has a quadratic model, and `Result w0` is false. Only a nonzero third-order term on disjoint path sets rules out a quadratic model. The hypothesis supplies that term, and step 5 uses it.

```lean
/-- A world has a quadratic (decoherence-functional) model if some real kernel
`D o i j` reproduces every detection probability as a double sum over open paths.
Every quantum model (any state, any measurement) is of this form. -/
def HasQuadraticModel (w : World) : Prop :=
  ∃ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D o i j

/-- The detection statistics have no quadratic model, hence no quantum model. -/
def Result (w : World) : Prop := ¬ HasQuadraticModel w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline says what `Result` says: if I3 ≠ 0 on some disjoint triple, then no real kernel D gives prob(S,o) = Σ_{i,j∈S} D_o(i,j). The remarks about quantum theory go beyond the Lean statement but are correct. Quantum probabilities do take the form Σ Re Tr(E_o|ψ_i⟩⟨ψ_j|) with a real kernel, and the real part of a Hermitian decoherence functional fits the same template. Those remarks are a gloss on what the result means, not an extra claim about `Result`, so I let them pass. The sentence "only a nonzero third-order term rules out a quadratic model" is also true for finite path sets, because grade-2 additivity is equivalent to having a symmetric kernel. But it is not formalised.
- **From the wild part.** The proof never uses anything physical in the hypothesis. It is the contrapositive of a known identity: any quadratic measure has I3 = 0 on disjoint sets. That identity is pure algebra, the inclusion–exclusion of nine block sums, closed by `ring`. In Sorkin's framework, "genuine third-order interference" is defined as the measure not being grade-2, and grade-2 means quadratic or decoherence-functional. So the Result restates the definition of the hypothesis in its dual form, and its truth comes from known mathematics. The `w0` counterexample only shows the implication isn't vacuous. It doesn't make the content new.
- **Novelty.** This is the founding observation of the hypothesis's own source. Sorkin, "Quantum mechanics as quantum measure theory" (arXiv:gr-qc/9401003), introduces the hierarchy I_n and shows that measures built from a decoherence functional (quantum theory) have I3 ≡ 0. The motivation of the three-slit test (Sinha et al., arXiv:1007.4193, Science 2010) is that a nonzero I3 would rule out the Born rule, which is this same statement. It is also standard in the higher-order-interference literature, e.g. Barnum, Müller & Ujvári, arXiv:1403.4147, and Lee & Selby. I didn't run a separate web search. Both URLs you gave already state the result.
- **Verdict.** Not worth keeping. It's a correct but textbook restatement of Sorkin's definition, and the hypothesis is only used as a stand-in for "not quadratic".
