# Genuine third-order interference rules out every pairwise-kernel (quantum) model of the detection statistics

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [010-genuine-third-order-interference-rules-out-every-pairwise-ke-try3.lean](010-genuine-third-order-interference-rules-out-every-pairwise-ke-try3.lean)

## Result

If a multi-slit world shows genuine third-order interference, then no table of pairwise path couplings can reproduce its data. More precisely, there is no kernel `D o i j` (real, one per detector pixel `o` and per ordered pair of paths `i, j`) such that, for every set `S` of open slits and every pixel `o`,

  prob(S, o) = Σ_{i∈S} Σ_{j∈S} D(o, i, j).

This form covers every quantum description of the experiment. Take a Hilbert space of any dimension, any mixed state ρ, slits given by orthogonal projectors P_i, and any detector POVM element E_o. Then prob(S, o) = Tr(E_o P_S ρ P_S) with P_S = Σ_{i∈S} P_i, and that equals Σ_{i,j∈S} Re Tr(E_o P_i ρ P_j). So D(o,i,j) = Re Tr(E_o P_i ρ P_j) has exactly this form, and it is Sorkin's decoherence functional restricted to single paths. The result therefore says that once I3 ≠ 0 anywhere, no quantum model of the setup can exist, whatever its dimension, state, measurement or interference phases. This is a statement about every quantum model at once, not only about pure-state amplitudes.

## How it follows from the hypothesis

1. Assume, for contradiction, that some kernel `D` reproduces `prob`. The hypothesis gives pairwise disjoint path sets A, B, C and a pixel o with I3(A,B,C,o) ≠ 0.
2. Lemma `qL`: if X and Y are disjoint, the double sum over (X ∪ Y) × Z splits into the X × Z part plus the Y × Z part.
3. Lemma `qR`: if Y and Z are disjoint, the double sum over X × (Y ∪ Z) splits the same way.
4. Because A and C are disjoint and B and C are disjoint, A ∪ B is disjoint from C. So the seven double sums in I3 (over A∪B∪C, A∪B, B∪C, A∪C, A, B and C) all break into the nine block sums Q(X,Y) with X, Y ∈ {A, B, C}.
5. Count each block in I3. A diagonal block Q(X,X) appears once in the triple, twice among the pairs (with minus signs) and once among the singles, so it contributes 1 − 2 + 1 = 0. An off-diagonal block Q(X,Y) appears once in the triple and once in its own pair (with a minus sign), so it contributes 0. Hence I3 = 0, and the `ring` step checks this exactly.
6. This contradicts step 1, so no such kernel exists.

## Why the hypothesis is needed

The world `w0`, where nothing is ever detected, satisfies every modelling axiom and is reproduced by the zero kernel D ≡ 0. So `Result w0` is false. The kinematic axioms alone (nonnegativity, blocked slits, subnormalization) cannot exclude a pairwise-kernel model. Only a nonzero third-order term does.

```lean
/-- No pairwise path kernel `D o i j` (the form of every quantum model:
`D o i j = Re Tr(E_o P_i ρ P_j)`) reproduces the detection statistics. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D o i j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'm rejecting this. It is a well-formalized restatement of the definition Sorkin himself starts from, not a new consequence.

- **MATCH.** The English describes the Lean `Result` correctly. Lean proves that no real kernel D(o,i,j) gives prob(S,o) = Σ_{i,j∈S} D(o,i,j). The English adds that every quantum model, with D = Re Tr(E_o P_i ρ P_j), has this form. That is a standard identity, and it only narrows the class of models being ruled out, so it does not overclaim. One weakness: the step from "no kernel" to "no quantum model of the setup" assumes the slits are ideal orthogonal projectors. That modelling choice is what the exotic-path / boundary-condition papers dispute (arXiv 1308.6065, 2505.05497). It still fits the formal statement, so I give it a YES.
- **FROM_WILD: NO.** The result is just the contrapositive of a well-known algebraic fact. A pairwise (quadratic, decoherence-functional) form forces I3 = 0 on disjoint sets. That is Sorkin's 1994 observation that the quantum measure is "grade-2" additive, so the third-order sum rule holds. The proof only expands the double sums into nine blocks and runs `ring`. Nothing physical is involved. The hypothesis is just the negation of the definition of "no third-order interference": Sorkin's hierarchy defines "level ≤ 2" as "comes from a biadditive decoherence functional", and I3 = 0 is how that shows up in the data. So this is "not level 2 ⇒ not level 2" with the bookkeeping written out. The `w0` example only shows that the hypothesis cannot be dropped, which is trivial. It does not show the result says anything beyond the hypothesis.
- **NOVELTY: KNOWN.** The fact is in Sorkin, gr-qc/9401003 (quantum measure theory and the hierarchy of sum rules). The literature routinely states that quadratic (Born-rule) probabilities make I3 vanish because interference comes only from pairs of paths (arXiv 1308.6065, 1810.08221). Barnum–Müller–Ududec / Ududec–Barnum–Emerson link the absence of third-order interference to the structure of quantum theory (0909.4787). Niestegge (1103.0638) treats "I2 ≠ 0, I3 = 0" as the defining feature of quantum theory. This statement is not new.
- **Search:** "Sorkin quantum measure decoherence functional third-order interference I3 vanishes Born rule grade-2 additivity".

Sources:
- [arXiv 1308.6065](https://arxiv.org/pdf/1308.6065)
- [arXiv 1103.0638](https://ar5iv.arxiv.org/html/1103.0638)
- [arXiv 1810.08221](https://arxiv.org/pdf/1810.08221)
- [arXiv 0909.4787](https://www.math.uwaterloo.ca/~jemerson/papers/0909.4787v1.pdf)
- [arXiv 2505.05497](https://arxiv.org/pdf/2505.05497)
- [arXiv 2508.12940](https://arxiv.org/pdf/2508.12940)
- [arXiv 1104.0091](https://arxiv.org/pdf/1104.0091)
- [arXiv 1402.0159](https://arxiv.org/pdf/1402.0159)
