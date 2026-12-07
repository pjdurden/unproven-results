# Third-order interference rules out every quadratic (pairwise-kernel) probability rule

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [010-third-order-interference-rules-out-every-quadratic-pairwise-try1.lean](010-third-order-interference-rules-out-every-quadratic-pairwise-try1.lean)

## Result

Suppose a multi-slit world has genuine third-order interference. Then no quadratic rule can produce its detection statistics. More precisely, no family of real kernels `K_o(i, j)` exists, one for each detector outcome `o` and each pair of individual paths `i, j`, such that for every set `S` of open slits

  prob(S, o) = Σ_{i ∈ S} Σ_{j ∈ S} K_o(i, j).

Every Born-rule model has this form:
- For pure states with complex, real or quaternionic amplitudes, `K_o(i, j) = Re(conj(ψ_i(o)) ψ_j(o))`.
- For mixed states and general measurements, `K_o(i, j) = Re Tr(E_o ρ_{ji})`.
- More generally, it covers any probability rule built from the interference of pairs of paths, which is what a decoherence functional describes.

So the hypothesis means that no Hilbert-space amplitude bookkeeping of any kind can reproduce the experiment.

The converse is also proved (`reverse`). If there is no third-order interference, a kernel always exists, and it can be built from the one-slit and two-slit data alone.

## How it follows from the hypothesis

1. For a kernel `K`, define the bilinear pairing `Bil K S T = Σ_{i∈S} Σ_{j∈T} K i j`. It splits over disjoint unions in each argument (`bil_union_left`, `bil_union_right`).
2. Assume `prob S o = Bil (K o) S S`, and take mutually disjoint sets `A, B, C`. Then `A ∪ B` and `C` are also disjoint.
   - Split `Bil(A∪B∪C, A∪B∪C)` into 9 cross terms.
   - Split each of `Bil(A∪B, A∪B)`, `Bil(B∪C, B∪C)` and `Bil(A∪C, A∪C)` into 4 cross terms.
3. Put these into Sorkin's `I3`. Every cross term cancels, so `I3 = 0` for every disjoint triple (`quad_I3_zero`).
4. The hypothesis supplies a disjoint triple with `I3 ≠ 0`. This contradicts step 3, so no kernel exists (`main`).
5. Converse (`reverse`). Assume all third-order terms vanish.
   - Apply `I3({a}, S, {b}) = 0` repeatedly. By induction on `S`, this gives `prob(insert a S) = prob S + prob{a} + Σ_{j∈S} I2({a},{j})` (`insert_step`).
   - Set `K(i,i) = prob{i}` and `K(i,j) = I2({i},{j})/2` for `i ≠ j`. A second induction shows that this `K` reproduces every `prob S` (`quad_of_not`).

## Why the hypothesis is needed

In the world `w0`, nothing is ever detected. The zero kernel reproduces all of its statistics, so the Result fails there (`needs`). Together with `reverse`, this shows the Result is equivalent to the hypothesis. It is still not a restatement. The hypothesis says that one combination of numbers is nonzero. The Result says that the whole class of quadratic probability rules fails, including every Born-rule variant.

```lean
/-- The statistics have a quadratic ("pairwise interference", decoherence-functional)
model: a real kernel on pairs of individual paths, for each outcome, whose sum over
the open paths gives every detection probability. Every Born-rule model, with pure
or mixed states and real, complex or quaternionic amplitudes, is of this form. -/
def QuadraticModel (w : World) : Prop :=
  ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ S o, w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j

def Result (w : World) : Prop := ¬ QuadraticModel w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean Result is only `¬ QuadraticModel w`: no real kernel K_o(i,j) has a double sum over the open paths equal to prob(S,o) for every S. The headline and the first paragraph of the English say this correctly. The prose then claims more. It says the hypothesis means "no Hilbert-space amplitude bookkeeping of any kind can reproduce the experiment". That is too strong: Hilbert-space amplitudes with a probability rule that is not quadratic are not covered by the kernel class. The claims that `reverse` and `needs` make the Result "equivalent to the hypothesis" refer to side theorems, not to Result. The statement about mixed states and general POVMs (K = Re Tr(E_o ρ_ji)) is fine. Since I am unsure, the answer is NO.
- **FROM_WILD.** The proof is the contrapositive of a textbook identity: any quadratic or bilinear set function has I3 = 0 on disjoint triples. This is Sorkin's 1994 observation that quantum measures are grade-2 additive. The hypothesis is just "I3 ≠ 0", and the argument uses it only to contradict that identity. It does nothing physical. The authors also prove the converse: I3 ≡ 0 holds exactly when a kernel exists. So Result is logically equivalent to ¬Hypothesis-for-all-triples. The Result is a restatement, under the known correspondence between grade-2 measures and decoherence functionals, of the definition of "third-order interference". The "wild" content (the Born rule fails) is assumed, not derived.
- **NOVELTY.** Known. Sorkin, gr-qc/9401003, defines grade-k as I_{k+1} = 0 and shows that quantum (decoherence-functional) measures are grade-2. Gudder's quantum measure theory papers show μ(A) = D(A,A) is a q-measure, i.e. I3 = 0, and also cover the converse: a grade-2 measure on a finite space comes from a symmetric bilinear form. The kernel construction K(i,i) = μ{i}, K(i,j) = I2({i},{j})/2 is the standard one. Ududec–Barnum–Emerson (arXiv:1007.4193 context) treat the same equivalence. Searched: "Sorkin quantum measure grade-2 additivity equivalent to decoherence functional third-order interference vanishes". The Lean formalization might be new, but the mathematics is folklore. Verdict: not worth keeping.

Sources:
- [Sorkin, Quantum mechanics as quantum measure theory (gr-qc/9401003)](https://arxiv.org/abs/gr-qc/9401003)
- [Gudder, Quantum measure and integration theory (arXiv:0909.2203)](https://arxiv.org/pdf/0909.2203)
- [Gudder, Quantum measures and the coevent interpretation (arXiv:1005.2242)](https://arxiv.org/pdf/1005.2242)
- [Gudder, Finite quantum measure spaces (IU)](https://iulg.sitehost.iu.edu/qliqc/finiteQMS.pdf)
- [Quantum measure theory notes (IU)](https://iulg.sitehost.iu.edu/qliqc/QMT.pdf)
- [arXiv:2607.23745](https://arxiv.org/pdf/2607.23745)
- [Ududec–Barnum–Emerson context (arXiv:1007.4193)](https://arxiv.org/abs/1007.4193)
