# Retrocausality means some past event and some property of the hidden state have a joint probability that depends on a future setting

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [003-retrocausality-means-some-past-event-and-some-property-of-th-try1.lean](003-retrocausality-means-some-past-event-and-some-property-of-th-try1.lean)

## Result
Take a hidden-state account of a two-wing experiment. Fix a measurable set A of pasts and a measurable set S of hidden states. With settings (a, b), the joint probability that the past lies in A and the hidden state lies in S is

  P_{a,b}(A, S) = ∫_A hidden(a, b)(o)(S) d past(o).

**Result:** there is one measurable past event A and one measurable hidden-state event S such that changing the setting on one wing alone (A's or B's, with the other setting held fixed) changes P(A, S).

The Hypothesis only says that the hidden-state laws for two settings differ on a non-null set of pasts. It gives no single finite test that tells them apart. The Result gives one: a single pair of events. It needs no conditioning on pasts of probability zero and no infinite family of tests. In physical terms, the statistics of the present hidden state, restricted to one ordinary past event, carry information about a setting that will be chosen later.

## How it follows from the hypothesis
1. The Hypothesis gives settings that differ on one wing. Call the two hidden-state kernels κ = hidden(a, b) and η = hidden(a′, b), or use the B-wing version. These kernels are not equal almost everywhere under `past`.
2. Suppose, for contradiction, that every rectangle gives equal joint probabilities: ∫_A κ(o)(S) = ∫_A η(o)(S) for all measurable A and S.
3. By `compProd_apply_prod`, these integrals are the values of the joint measures `past ⊗ₘ κ` and `past ⊗ₘ η` on the rectangle A × S.
4. Measurable rectangles form a π-system that generates the product σ-algebra on ℝ × ℝ (`isPiSystem_prod`, `generateFrom_prod`). Both joint measures are finite. They agree on this π-system and on the whole space. By the uniqueness theorem (`ext_of_generate_finite`), `past ⊗ₘ κ = past ⊗ₘ η`.
5. ℝ is countably generated, so equal joint measures force the kernels to agree almost everywhere (`ae_eq_of_compProd_eq`). This contradicts step 1.
6. So some rectangle A × S separates the two settings. This gives the Result for the wing that the Hypothesis named.

## Why the hypothesis is needed
In the world `mkW` where every setting gives the same hidden-state kernel (a point mass at 0), every joint probability P(A, S) is the same for all settings. So the Result fails there (`needs`). The converse also holds (`reverse`): if the kernels agree almost everywhere, then all the restricted integrals agree. So the Result holds exactly when the retrocausal dependence is present.

```lean
open MeasureTheory ProbabilityTheory

/-- Joint probability that the past lies in `A` and the hidden state lies in `S`,
were the settings `a`, `b`. -/
def jointProb (w : World) (a : Fin w.sA) (b : Fin w.sB) (A S : Set ℝ) : ENNReal :=
  ∫⁻ o in A, w.hidden a b o S ∂w.past

/-- Some single past event and single hidden-state event have a joint probability
that changes when one future setting is changed with the other held fixed. -/
def Result (w : World) : Prop :=
  ∃ (A S : Set ℝ), MeasurableSet A ∧ MeasurableSet S ∧
    ((∃ (a a' : Fin w.sA) (b : Fin w.sB), jointProb w a b A S ≠ jointProb w a' b A S) ∨
     (∃ (a : Fin w.sA) (b b' : Fin w.sB), jointProb w a b A S ≠ jointProb w a b' A S))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Result says there are measurable sets A (pasts) and S (hidden states), and a change of one wing's setting with the other held fixed, such that ∫_A hidden(·)(o)(S) d past changes. The English "Result" paragraph says the same thing. Three overreaches, none of them in the formal statement:
  - The header says "Retrocausality *means*…". That reads as an equivalence, but the Result is only the forward direction. The converse is in a separate lemma (`reverse`).
  - "Statistics of the present hidden state … carry information about a setting chosen later" makes jointProb sound observable. It isn't. `hidden a b` is a counterfactual kernel ("were the settings set to a, b"), and nothing in `World` ties it to observed frequencies. When `choose` depends on the past, P_{a,b}(A,S) isn't even an observed conditional probability.
  - "No infinite family of tests": the proof finds the separating rectangle by contradiction, so it doesn't actually produce a finite test.
  
  These don't change what the Result asserts, so the match passes, but only just.
- **From the wild part.** No. The Result is the Hypothesis restated in measure theory. "Two Markov kernels on a countably generated space agree μ-a.e." is equivalent to "μ⊗κ = μ⊗η", which is equivalent to "they agree on measurable rectangles" (π-λ / Dynkin uniqueness). This is textbook material, and the cited Mathlib lemmas (`ae_eq_of_compProd_eq`, `ext_of_generate_finite`, `isPiSystem_prod`) do all the work. The authors' own `needs` and `reverse` theorems show Result ⇔ Hypothesis, so it is a reformulation, not a consequence. Nothing about retrocausality is used:
  - `agrees` (the Born rule) is never used.
  - `respond` is never used.
  - `LocallyCausal` and Bell are never used.
  - The spacetime structure (`Precedes`, `Spacelike`) is never used.
  
  The same theorem holds for any family of kernels indexed by any parameter.
- **Physics.** Nothing is gained. The physics content of retrocausal models is that measurement dependence, ρ(λ|a,b) ≠ ρ(λ), is attributed to future settings and lets local models reproduce Bell correlations. That idea is standard and has been studied quantitatively, including how much measurement dependence is needed and causal vs. retrocausal costs. Here, "the λ-distribution depends on the settings, as seen on some event" is just the definition of measurement dependence. The formalization also can't tell retrocausality apart from superdeterminism or common causes, because `hidden` is indexed by settings with no causal semantics attached. So even the Hypothesis doesn't pin down the "wild" part.
- **Novelty.** Known on both fronts: the mathematics (uniqueness of measures on a π-system / identification of kernels via compProd) is standard, and the physics (setting-dependence of the hidden-variable distribution, a.k.a. measurement dependence) is established. I ran one web search, not a thorough survey.
- **Verdict:** don't keep it. It's a correct but trivial measure-theoretic restatement of the definition.

Sources:
- [Price 2010, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
- [Measurement-dependence cost for Bell nonlocality: causal vs retrocausal models, arXiv:2007.11903](https://arxiv.org/pdf/2007.11903)
- [Quantum causal models, faithfulness and retrocausality, arXiv:1506.08925](https://arxiv.org/pdf/1506.08925)
- [A Lenient Causal Arrow of Time?, arXiv:1807.00513](https://arxiv.org/pdf/1807.00513)
- [Measurement dependence in a Bell inequality arising from the dynamics of hidden variables, arXiv:2307.07655](https://arxiv.org/pdf/2307.07655)
- [Extending Bell's Theorem: Nonlocality via Measurement Dependence, arXiv:2602.11300](https://arxiv.org/html/2602.11300v1)
