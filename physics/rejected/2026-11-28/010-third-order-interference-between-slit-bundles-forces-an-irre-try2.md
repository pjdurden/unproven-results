# Third-order interference between slit bundles forces an irreducible interference term on at least three individual slits

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [010-third-order-interference-between-slit-bundles-forces-an-irre-try2.lean](010-third-order-interference-between-slit-bundles-forces-an-irre-try2.lean)

## Result
Take a set T of individual slits and a detector outcome o. Define the irreducible interference coefficient of T at o, which is the Möbius coefficient of the detection statistics:

κ(T,o) = Σ_{U ⊆ T} (-1)^{|T \ U|} · prob(U,o).

When T consists of n single slits, κ(T,o) is Sorkin's n-th order term I_n on those slits.

**Result:** there is a set T of at least three individual slits and an outcome o with κ(T,o) ≠ 0. In words, some n ≥ 3 single slits carry a genuine n-path interference term.

The hypothesis only talks about three bundles of slits, A, B and C, and each bundle can be large. The Result says this interference cannot live only at the level of bundles. It has to show up as a nonzero irreducible term on a definite set of at least three single slits. An experiment that opens slits one at a time can, in principle, find that set.

## How it follows from the hypothesis
1. **Sign sum (`sum_powerset_sign`).** For a nonempty finite set X, Σ_{V ⊆ X} (-1)^{|V|} = 0. Split off one element and the subsets cancel in pairs.
2. **Möbius inversion (`prob_eq_sum_kappa`).** For every S, prob(S,o) = Σ_{T ⊆ S} κ(T,o).
   - Write each κ(T) as a sum over all U ⊆ S, with a guard U ⊆ T.
   - Swap the two sums.
   - For a fixed U, reindex the T with U ⊆ T ⊆ S as U ∪ V, where V ⊆ S \ U.
   - By step 1 the inner sum vanishes unless U = S.
3. **Common ground set (`prob_eq_sum_sub`).** If S ⊆ X, then prob(S,o) = Σ_{U ⊆ X} [U ⊆ S] κ(U,o).
4. **Empty coefficient (`kappa_empty`).** κ(∅,o) = prob(∅,o) = 0, by `blocked`.
5. **Decomposition of I3 (`I3_eq_sum`).** Let A, B, C be pairwise disjoint and X = A∪B∪C. Expand all seven probabilities in I3 using step 3.
   - Disjointness gives U ⊆ A ⇔ (U ⊆ A∪B and U ⊆ A∪C), and the same for B and C.
   - If U lies in all three pairwise unions, then U = ∅, and step 4 makes its term zero.
   - Checking the eight cases shows that I3(A,B,C,o) is the sum of κ(U,o) over the U ⊆ X that lie inside none of A∪B, B∪C or A∪C.
6. **Main argument.** The hypothesis gives disjoint A, B, C and an outcome o with I3 ≠ 0.
   - By step 5, some U in the sum has κ(U,o) ≠ 0.
   - That U lies inside none of the pairwise unions, so it contains a point c ∈ C, a point a ∈ A and a point b ∈ B.
   - Disjointness makes a, b and c distinct, so |U| ≥ 3.

## Why the hypothesis is needed
In the world `w0`, where nothing is ever detected, every probability is 0. So every κ(T,o) is 0 and the Result fails. Every Born-rule world also fails the Result, because its Möbius coefficients vanish for all |T| ≥ 3. The nonzero coefficient on three or more single slits comes from the irreducible third-order content of the hypothesis.

```lean
/-- Irreducible interference coefficient of a set `T` of individual slits at
outcome `o` (the Möbius coefficient of the detection statistics). For `n`
single slits it is Sorkin's `n`-th order interference term on those slits. -/
def kappa (w : World) (T : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T \ U).card * w.prob U o

/-- Some set of at least three individual slits carries a nonzero irreducible
interference term at some detector outcome. -/
def Result (w : World) : Prop :=
  ∃ (T : Finset (Fin w.nPaths)) (o : Fin w.nOut), 3 ≤ T.card ∧ kappa w T o ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and the "Result" paragraph say what the Lean `Result` says: some T with |T| ≥ 3 and an outcome o have κ(T,o) ≠ 0. Two side claims are only made in prose and are never formalised. One is "κ on n single slits is Sorkin's I_n." The other is "every Born-rule world fails the Result." Both are standard facts and neither strengthens the theorem, so I let them pass.

- **FROM_WILD: NO. The Result is the hypothesis restated.** The step from Hypothesis to Result uses nothing but Möbius inversion (inclusion–exclusion) on the finite lattice of slit subsets, plus `blocked`. The converse is also true:
  - Pick a nonzero κ(T) with |T| ≥ 3 and T as small as possible.
  - Split T into three nonempty disjoint bundles A, B, C.
  - By the paper's own step 5, I3(A,B,C) is the sum of κ(U) over the U ⊆ T that meet all three bundles.
  - Every such U has |U| ≥ 3. By minimality κ(U) = 0 for every such U except U = T, so I3(A,B,C) = κ(T) ≠ 0.
  
  So Hypothesis ⇔ Result in every `World`. The "wild" content, that the Born rule fails at third order, comes in whole as an assumption and goes out in a different notation. The physics adds no constraint and the derivation gives no new physics. "Bundle-level I3 ≠ 0 implies single-slit irreducible terms of order ≥ 3" is the contrapositive of a textbook fact: a grade-2 measure (all Möbius coefficients of order ≥ 3 are zero) has I3 = 0 on all disjoint sets, because I3 = 0 is the same as I2 being additive in each argument. The `w0` counterexample shows only that the Result is not a tautology. It does not show the result depends on anything physical.

- **NOVELTY: KNOWN.** This is Sorkin's hierarchy itself:
  - Sorkin (gr-qc/9401003) defines the grade-k measures, I_n, and the result that if I_n vanishes then I_{n+1} vanishes.
  - Salgado (gr-qc/9903015, "Some identities for the quantum measure and its generalizations") shows I_{n+1} = 0 is the same as I_n being additive in each disjoint argument. Together with the Möbius-coefficient description, that is exactly this equivalence between bundles and single slits.
  - The same recursion appears again in arXiv:1909.07265.
  
  Search used: "Sorkin quantum measure hierarchy I_n vanishing implies higher vanish Möbius inclusion-exclusion grade-2 measure."

- **Verdict:** not worth keeping. It is known combinatorics wearing a physics label, and it is equivalent to its own hypothesis.

Sources:
- [Sorkin, Quantum Mechanics as Quantum Measure Theory (gr-qc/9401003)](https://arxiv.org/pdf/gr-qc/9401003)
- [Salgado, Some identities for the quantum measure and its generalizations (gr-qc/9903015)](https://ar5iv.labs.arxiv.org/html/gr-qc/9903015)
- [INSPIRE record for Salgado](https://inspirehep.net/literature/496233)
- [Schwinger's Picture of QM III (arXiv:1909.07265)](https://arxiv.org/pdf/1909.07265)
- [Quantum Covers in Quantum Measure Theory (0809.1951)](https://ar5iv.labs.arxiv.org/html/0809.1951)
