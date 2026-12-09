# Genuine three-path interference rules out every quadratic (Born-type) probability model

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [010-genuine-three-path-interference-rules-out-every-quadratic-bo-try1.lean](010-genuine-three-path-interference-rules-out-every-quadratic-bo-try1.lean)

## Result
Suppose a multi-slit world has genuine third-order interference. Then there is no real kernel `K o i j` (one for each detector outcome `o` and each pair of paths `i, j`) such that, for every set of open slits `S`,

  prob(S, o) = Σ_{i∈S} Σ_{j∈S} K o i j.

These "quadratic measures" cover every theory of second order. That includes the Born rule with pure or mixed states, any POVM, and real, complex or quaternionic Hilbert spaces. In all of these, prob(S, o) = Re⟨ψ_S|E_o|ψ_S⟩ with ψ_S = Σ_{i∈S} ψ_i, so K o i j = Re⟨ψ_i|E_o|ψ_j⟩. So a single nonzero Sorkin term at one pixel is enough to rule out every quantum-mechanical description of the whole experiment, whatever the state, measurement or number field. It also rules out any model in which three-slit patterns are fixed by the one-slit and two-slit patterns through a pairwise kernel.

## How it follows from the hypothesis
1. `quad_union`: for disjoint `A, B`, the double sum over `A ∪ B` splits into four blocks: `Q(A) + X(A,B) + X(B,A) + Q(B)`. Here `Q` is the diagonal block and `X` is the cross block.
2. `cross_union_left` and `cross_union_right`: a cross block over `A ∪ B` (on either side) is additive when `A, B` are disjoint.
3. `third_order_vanishes`: `A ∪ B` and `C` are disjoint. Expanding `Q(A∪B∪C)`, `Q(A∪B)`, `Q(B∪C)` and `Q(A∪C)` with steps 1 and 2 gives nine block terms. In the alternating Sorkin combination, every block cancels, so the third-order term of any quadratic measure is identically zero.
4. `main`: the Hypothesis gives disjoint `A, B, C` and an outcome `o` with `I3 ≠ 0`. Assume a kernel `K` reproduces `prob`. Substituting it into `I3` and applying step 3 to `K o` gives `I3 = 0`, which is a contradiction.

## Why the hypothesis is needed
The dark world `w0` (nothing is ever detected) is reproduced by the zero kernel, so it is quadratic and the Result fails there. More generally, any world produced by an actual quantum state and measurement has a kernel. Only a nonzero third-order term rules out every such kernel.

```lean
/-- The detection statistics of `w` are a quadratic (second-order, Born-type) measure:
some real kernel `K o i j` over pairs of paths reproduces every configuration. -/
def QuadraticModel (w : World) : Prop :=
  ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j

def Result (w : World) : Prop := ¬ QuadraticModel w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Verdict: not worth keeping.** This is Sorkin's 1994 theorem read backwards. It is correctly formalised, but the result is a textbook fact.

- **MATCH.** The core of the English claim matches the Lean. The hypothesis gives some disjoint A, B, C and an outcome o with I3 ≠ 0, and the result says no real kernel K satisfies prob(S, o) = Σ_{i∈S} Σ_{j∈S} K o i j for every S. The English then goes beyond what Lean states:
  - It claims quadratic measures cover "the Born rule with pure or mixed states, any POVM, and real, complex or quaternionic Hilbert spaces".
  - It claims the result "rules out every quantum-mechanical description of the whole experiment, whatever the state, measurement or number field".
  - Lean proves neither. Both rest on an unformalised modelling step: that closing a slit simply deletes its amplitude, so ψ_S = Σ_{i∈S} ψ_i. Whether that step is valid is exactly what "non-classical path" papers dispute. One example is 1103.0638, which argues that boundary conditions give a nonzero I3 even in standard quantum theory.
  - So the English says more than Result, and I mark it NO.

- **FROM_WILD.** The result is the contrapositive of known mathematics, not a consequence of anything wild:
  - The underlying fact is that any quadratic measure μ(S) = Σ_{i,j∈S} K_ij has I3 = 0 on disjoint sets. This is pure algebra about double sums. It is Sorkin's original observation that quantum theory is a "quadratic" measure theory obeying the three-term sum rule, and it is the motivating identity of gr-qc/9401003 itself.
  - The hypothesis I3 ≠ 0 only negates that identity. The proof never uses anything physical about the hypothesis. The modelling fields (nonnegativity, the blocked condition, subnormalisation) also play no role.
  - In effect, the result restates "I3 ≠ 0 ⇒ the measure is not of grade 2", which is what Sorkin's hierarchy defines. It is a definitional unpacking, not a new consequence. The `w0` argument for "why the hypothesis is needed" only shows the result isn't vacuous, which is trivial.

- **NOVELTY.** The result is known:
  - It is standard in Sorkin (1994), "Quantum mechanics as quantum measure theory", which uses the term "quadratic measure" for this.
  - It is also standard in Sinha et al. (2010, arXiv:1007.4193), one of the sources cited in the hypothesis, and in the follow-up literature on higher-order interference: density cubes (1308.2822), no-signalling in higher-order theories (1308.6065), and Ududec–Barnum–Emerson (0909.4787).
  - All of these state that the Born rule implies I3 = 0, so I3 ≠ 0 rules out Born-type (quadratic) models. The search found nothing new here.
  - Search query: "Sorkin quantum measure third-order interference vanishes quadratic measure I3=0 Born rule".

Sources:
- https://arxiv.org/abs/gr-qc/9401003
- https://arxiv.org/abs/1007.4193
- [Third-order interference and … (1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Density cubes and higher-order interference theories](https://arxiv.org/pdf/1308.2822)
- [Violation of no signaling in higher order quantum measure theories](https://arxiv.org/pdf/1308.6065)
- [Ududec–Barnum–Emerson, Waterloo](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [Three-slit experiments and quantum nonlocality](https://arxiv.org/pdf/1104.0091)
- [Interference in Quantum Mechanics (2508.12940)](https://arxiv.org/pdf/2508.12940)
