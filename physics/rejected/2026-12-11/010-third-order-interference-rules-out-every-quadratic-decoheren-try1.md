# Third-order interference rules out every quadratic (decoherence-functional) model, including mixed-state quantum mechanics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [010-third-order-interference-rules-out-every-quadratic-decoheren-try1.lean](010-third-order-interference-rules-out-every-quadratic-decoheren-try1.lean)

## Result
Suppose a multi-slit world has genuine third-order interference. Then its detection statistics cannot be written as

prob(S, o) = Σ_{i∈S} Σ_{j∈S} D(i, j, o)

for any real kernel D, whatever its values. Such a kernel is a decoherence functional. Every quantum model has one: pure or mixed states, a Hilbert space of any dimension, and any POVM detector, since then D(i,j,o) = Re Tr(ρ_{ij} E_o). So a world with genuine third-order interference cannot be simulated by any quantum system. Adding hidden degrees of freedom, environments or noise does not change this.

## How it follows from the hypothesis
1. Define the cross sum g(X, Y) = Σ_{i∈X} Σ_{j∈Y} E(i, j). If a kernel model exists, then for each outcome o the map S ↦ prob(S, o) equals g(S, S), with E = D(·,·,o).
2. g splits over disjoint unions in its left argument (lemma `gl`) and in its right argument (lemma `gr`). Both follow from `Finset.sum_union`, and the right one also uses `Finset.sum_add_distrib`.
3. The hypothesis gives disjoint A, B, C. Then A ∪ B is disjoint from C, by `Finset.disjoint_union_left`.
4. Expand every term of I3 into the nine cross sums g(X, Y) with X, Y ∈ {A, B, C} (`kernel_I3`). Each diagonal term g(A, A) appears with coefficient 1 − 2 + 1 = 0. Each cross term g(A, B) appears with coefficient 1 − 1 = 0. So I3 = 0, which `ring` checks.
5. This contradicts I3 ≠ 0 at the outcome the hypothesis supplies, so no kernel model exists (`main`).

## Why the hypothesis is needed
In the dark world `w0` nothing is ever detected. It has the zero kernel D = 0, so Result fails there (`needs`). More generally, every ordinary quantum (Born-rule) world has such a kernel. Ruling the kernel out takes a nonzero third-order term, and that is exactly the wild claim.

```lean
/-- Cross sum of a two-point kernel over a pair of path sets. -/
def pairSum {n : ℕ} (E : Fin n → Fin n → ℝ) (X Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, E i j

/-- The statistics come from a decoherence functional: a real two-path kernel,
which covers every quantum model (pure or mixed states, any POVM). -/
def KernelModel (w : World) : Prop :=
  ∃ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ,
    ∀ S o, w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D i j o

def Result (w : World) : Prop := ¬ KernelModel w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result is ¬KernelModel. That says no real kernel D satisfies prob(S,o) = Σ_{i,j∈S} D(i,j,o). The English headline says this and no more.
  - The extra English claims are not proved in Lean. These are "every quantum model has one, D = Re Tr(ρ_ij E_o)" and "no hidden degrees of freedom help". They are standard facts, though, and they only explain what the kernel covers. They do not strengthen the theorem.
  - D does not have to be symmetric or Hermitian. That makes the result slightly stronger than stated, which is harmless.
- **FROM_WILD: NO.** The proof only uses the identity that I3 is zero for any S ↦ Σ_{i,j∈S} E(i,j). That identity is pure algebra: diagonal terms cancel as 1−2+1 and cross terms as 1−1.
  - Result is just the contrapositive of the defining fact behind Sorkin's hierarchy: grade-2 (quadratic) measures, i.e. measures that come from a decoherence functional, have I3 = 0. Sorkin built the hierarchy precisely so that I3 ≠ 0 means "not quadratic". So the hypothesis enters only as "I3 ≠ 0", and the Result restates what the hypothesis means. It is not a consequence that depends on the wild claim being true.
  - "Post-quantum, so not simulable by QM" is the hypothesis's own definition repeated in kernel language. The `needs` witness w0 is trivial too.
- **NOVELTY: KNOWN.** This is Sorkin 1994, "Quantum mechanics as quantum measure theory" (https://arxiv.org/abs/gr-qc/9401003): quantum measures are grade 2, they come from a decoherence functional, and I3 = 0 for them. It also appears in the three-slit literature (Sinha et al., https://arxiv.org/abs/1007.4193) and in the GPT treatments of Barnum, Emerson and Ududec.
  - One web search ("Sorkin quantum measure decoherence functional third-order interference I3 vanishes quadratic measure") found sources saying quantum theory forbids I3. None of them spelled out the decoherence-functional equivalence. For that I'm relying on Sorkin 1994 itself.
- **Verdict:** not worth keeping. It is a correctly formalized tautology of the definitions.

Sources:
- [Sorkin, gr-qc/9401003](https://arxiv.org/abs/gr-qc/9401003)
- [Sinha et al., 1007.4193](https://arxiv.org/abs/1007.4193)
- [Third-order interference (1103.0638)](https://ar5iv.arxiv.org/html/1103.0638)
- [Barnum–Emerson–Ududec 0909.4787](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [Three-slit experiments and quantum nonlocality](https://arxiv.org/pdf/1104.0091)
- [Violation of no signaling in higher order quantum measure theories](https://arxiv.org/pdf/1308.6065)
