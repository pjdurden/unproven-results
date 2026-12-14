# Genuine third-order interference rules out every pairwise (decoherence-kernel) probability rule, including the Born rule

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-rules-out-every-pairwise-de-try1.lean](010-genuine-third-order-interference-rules-out-every-pairwise-de-try1.lean)

## Result
Fix a world and a detector outcome `o`. Suppose the hypothesis holds. Then no real kernel `K o i j` on pairs of paths reproduces the detection statistics in the form

  prob S o = ∑_{i ∈ S} ∑_{j ∈ S} K o i j.

This holds for every possible kernel. It need not be symmetric, positive or normalised.

Every rule in which probability is a quadratic form in path amplitudes has this shape. That covers:
- the Born rule for pure states, where K o i j = Re(ψ_i(o) · conj ψ_j(o));
- mixtures and density matrices;
- arbitrary (even non-positive) decoherence functionals.

So genuine three-path interference is enough to rule out the whole quadratic-measure framework of quantum theory, and not just the pure-state Born rule. This uses no other assumption.

## How it follows from the hypothesis
1. Define the bilinear pairing `pairForm K X Y = ∑_{i∈X} ∑_{j∈Y} K i j`.
2. The pairing is additive in each slot over disjoint unions (`pf_union_left` and `pf_union_right`, from `Finset.sum_union` plus distributing the inner sum).
3. Take mutually disjoint A, B, C. Then A ∪ B is disjoint from C. Expanding `pairForm K S S` for S = A∪B∪C, A∪B, B∪C, A∪C, A, B, C gives a total of 9 cross terms. In Sorkin's alternating combination, each diagonal term XX appears with coefficients +1 − 2 + 1 = 0, and each off-diagonal term XY appears with +1 − 1 = 0. So the combination is identically zero (`pf_I3`).
4. Suppose some kernel `K` reproduced `prob`. Rewrite every probability in `I3 w A B C o` using it. By step 3 the result is 0, which contradicts the hypothesis's `I3 w A B C o ≠ 0`.

## Why the hypothesis is needed
In the world `w0`, where nothing is ever detected, the statistics are reproduced exactly by the zero kernel. So the Result fails there, and it cannot be proved without the third-order interference assumption.

```lean
/-- The bilinear pairing of path sets `X`, `Y` induced by a kernel `K` on pairs of paths. -/
def pairForm (n : ℕ) (K : Fin n → Fin n → ℝ) (X Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, K i j

/-- No pairwise kernel (decoherence functional, density matrix, or Born-rule amplitude
product) reproduces the detection statistics as a quadratic measure. -/
def Result (w : World) : Prop :=
  ¬ ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      w.prob S o = pairForm w.nPaths (K o) S S
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal `Result` says there is no single kernel family `K : outcome → path → path → ℝ` that reproduces `prob` at every outcome at once. The English opens with "Fix a world and a detector outcome `o`… then no real kernel `K o i j` reproduces the detection statistics." Read literally, that says the obstruction holds at whatever `o` you fix. That is false. The hypothesis only makes `I3 ≠ 0` at some witnessing outcome, and at the other outcomes a kernel may fit perfectly. The Lean statement is the weaker global version, so the English overstates it. The physics framing also claims more than the formal result shows. "Rules out the whole quadratic-measure framework of quantum theory" is offered as a consequence, but all the formalisation contains is a real-kernel sum over path pairs. Nothing in it connects that sum to density matrices, Hilbert spaces or decoherence functionals beyond the docstring. The point about real `K` is harmless, because Re(ψ_i ψ̄_j) is real, but the representation claims are interpretation, not something Lean checked.
- **FROM_WILD.** This is the defining property of Sorkin's hierarchy restated in the contrapositive. A grade-2 (quadratic) measure is exactly one with I3 ≡ 0 on disjoint triples, so "I3 ≠ 0 ⇒ not quadratic" is a known algebraic identity: the 9 terms cancel. The hypothesis is used only as a single instance (`I3 ≠ 0` at one triple and one outcome), and the work is done by bilinearity of `pairForm`, which is ordinary mathematics. The "Why the hypothesis is needed" argument (`w0` with the zero kernel) only shows the hypothesis isn't vacuous. It doesn't show the result has any physical content beyond the definition. The modelling assumptions (`nonneg`, `blocked`, `subnormalized`) aren't used at all.
- **NOVELTY.** This is Sorkin 1994 (gr-qc/9401003): quantum measures have grade 2, so I3 vanishes, and nonzero I3 is exactly what goes beyond the quadratic/Born rule. Sinha et al. 2010 (arXiv:1007.4193) and later work state it the same way. Decoherence-functional versions of the statement are standard in the quantum-measure literature. My search did not turn up a paper that states it in exactly the decoherence-functional wording. One search ("Sorkin quantum measure third-order interference I3 vanishes quadratic measure decoherence functional Born rule") confirmed that the "Born rule quadratic ⇒ I3 = 0, I3 ≠ 0 ⇒ beyond quadratic" equivalence is textbook material in this field.
- **Verdict.** Don't keep it. It is a tautological restatement of Sorkin's definition with an overstated English gloss.

Sources:
- [Sorkin 1994, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., arXiv:1007.4193](https://arxiv.org/abs/1007.4193)
- [Third-order interference and… (arXiv:1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Many-particle interference to test Born's rule (arXiv:1810.08221)](https://arxiv.org/pdf/1810.08221)
- [Violation of no signaling in higher order quantum measure theories (arXiv:1308.6065)](https://arxiv.org/pdf/1308.6065)
- [Three-slit experiments and quantum nonlocality (arXiv:1104.0091)](https://arxiv.org/pdf/1104.0091)
