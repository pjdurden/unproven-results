# Randomly jamming shutters cannot hide third-order interference: the misfit to every pairwise rule is at least a fixed constant times the chance that no shutter jams

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
- Lean: [010-randomly-jamming-shutters-cannot-hide-third-order-interferen.lean](010-randomly-jamming-shutters-cannot-hide-third-order-interferen.lean)

## Result
Suppose the shutters of a multi-slit experiment are unreliable. For each particle, every shutter either works, is jammed open, or is jammed shut. The jam pattern is drawn from a probability distribution `μ` that may be correlated between shutters in any way. It does not depend on which slits the experimenter tries to open.

A **pairwise rule** predicts the rate at a pixel as a background `c` plus a sum of real terms `D i j` over ordered pairs of slits chosen to be open. The term `D i i` is the contribution of slit `i` alone. The Born rule for one particle is of this form, with `c = 0` and `D i j` the real inner product of the amplitude vectors of slits `i` and `j` (lemma `born_is_pairRule`).

**Claim.** There are a pixel `o` and a constant `δ > 0`, depending only on the world, such that for every jam distribution `μ` and every pairwise rule, some slit setting `S` has

|observed faulty rate at `o` − pairwise prediction| ≥ δ · (probability that no shutter jams).

- If there is any nonzero chance that all shutters work, no pairwise rule fits the faulty data exactly, even when the background and all pair terms are chosen after seeing the data.
- The signal falls no faster than linearly in the chance of fault-free operation.
- This is not obvious, because particles that meet jammed shutters also contribute to third-order terms, with either sign. One might expect a conspiracy of correlated faults to cancel the effect.

The converse is also proved (`reverse`). The property therefore holds exactly in the worlds with genuine third-order interference, and ordinary two-path interference never produces it.

## How it follows from the hypothesis
Write f(S) for the rate at pixel `o`. For a set `T` of slits, let mob f T be the alternating sum of (−1)^|S| f(S) over S ⊆ T.

1. **Pairwise rules are invisible to large sets.** Adding a slit to `T` turns mob into a mob of differences (`mob_diff`). Three differences kill any pairwise rule, so mob vanishes on it whenever |T| ≥ 3 (`mob_pair'`).
2. **The hypothesis gives a nonzero alternating sum.** If mob f T were zero for all |T| ≥ 3, induction on the size of `S` would show that f is a pairwise rule (`pair_of_mob`). Every third-order term on disjoint sets would then vanish (`I3_of_pair`), contradicting the hypothesis.
3. **Choose a largest such set.** Take `T` of maximal size with |T| ≥ 3 and mob f T ≠ 0 (`exists_top`).
4. **A jam inside T contributes zero.** If a shutter in `T` is jammed, its setting has no effect, so the alternating sum cancels in pairs (`mob_inert`).
5. **Jams outside T change nothing.** Slits jammed open outside `T` add only alternating sums over strictly larger sets, and these vanish by maximality (`mob_shift`).
6. **No cancellation is possible.** Hence mob of the faulty rate at `T` equals q · mob f T, where q is the probability that all shutters in `T` work (`mob_faulty`). This q is at least the probability that no shutter jams.
7. **Conclude.** The alternating sum has 2^|T| terms. If every setting had misfit below δ times the fault-free probability, with δ = |mob f T| / 2^|T|, the sum would be too small to equal q · mob f T (`mob_lt`, `final_step`).

## Why the hypothesis is needed
If all third-order terms on disjoint sets vanish at every pixel, the rates are exactly a pairwise rule (`pair_of_I3`). With perfectly reliable shutters the misfit is then zero at every setting, so no `δ > 0` exists. This proves `reverse`. Applied to the world without third-order interference supplied by `notAlways`, it gives `needs`.

```lean
/-- The set of slits that are really open when the experimenter asks for `S` and the
shutters have jam pattern `φ`: `none` means the shutter works, `some true` means it
is jammed open, `some false` means it is jammed shut. -/
def effective {n : ℕ} (φ : Fin n → Option Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => φ i = some true ∨ (φ i = none ∧ i ∈ S))

/-- The observed rate at pixel `o` when the experimenter asks for `S` and the jam
pattern is drawn with probabilities `μ` for each particle. -/
def faultyRate (w : World) (μ : (Fin w.nPaths → Option Bool) → ℝ)
    (S : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  ∑ φ : Fin w.nPaths → Option Bool, μ φ * w.prob (effective φ S) o

/-- A general pairwise rule: a background plus a contribution from every ordered
pair of open slits (the diagonal terms are the single-slit contributions). -/
def pairRule {n : ℕ} (c : ℝ) (D : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  c + ∑ i ∈ S, ∑ j ∈ S, D i j

/-- There are a pixel and a constant `δ > 0` such that, for every distribution of
shutter jams and every pairwise rule, some slit setting shows a misfit of at least
`δ` times the probability that no shutter jams. -/
def Result (w : World) : Prop :=
  ∃ (o : Fin w.nOut) (δ : ℝ), 0 < δ ∧
    ∀ μ : (Fin w.nPaths → Option Bool) → ℝ,
      (∀ φ, 0 ≤ μ φ) → (∑ φ : Fin w.nPaths → Option Bool, μ φ = 1) →
      ∀ (c : ℝ) (D : Fin w.nPaths → Fin w.nPaths → ℝ),
        ∃ S : Finset (Fin w.nPaths),
          δ * μ (fun _ => none) ≤ |faultyRate w μ S o - pairRule c D S|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match**
- The Lean quantifiers agree with the English. The pixel `o` and δ > 0 are chosen first and depend only on the world. Then come every jam distribution μ (arbitrarily correlated, independent of the setting), every background `c` and every real `D`, and finally some setting `S` with misfit ≥ δ·μ(no jam).
- "No exact fit if μ(no jam) > 0" and "falls no faster than linearly" both follow directly.
- Three statements are not part of `Result`: the converse, the "holds exactly in" sentence and the Born-rule remark. The text attributes the first two to `reverse`/`needs` and the third to `born_is_pairRule`. I was not shown those lemmas, so keep them attached to the claim.
- δ is not universal. It is |mob f T|/2^|T|, so it can be arbitrarily small. "Fixed constant" in the headline must be read as "fixed for a given world", as the body says.

**From wild**
- The hypothesis is needed. If every I3 on disjoint sets vanishes, the rates are exactly a pairwise rule. Taking μ concentrated on "no jam" then gives zero misfit, so `Result` fails. Ordinary quantum (Born-rule) worlds in this model therefore do not satisfy it.
- The hypothesis is not just instantiated. A nonzero I3 for some sets must be turned into a nonzero alternating sum on a maximal set of at least 3 slits. Maximality is what removes the contributions from slits jammed open outside that set.
- It is not a pure restatement. With no jams it reduces to "the rates are not pairwise", which is equivalent to the hypothesis. The added content is that no correlated jam distribution can cancel the signal, with a linear bound.

**Objections (they limit the value but do not change the verdict)**
- The mathematics is elementary: random jamming acts triangularly on Möbius coefficients. The same argument should work at any order k, so nothing is special to third order except the hypothesis supplied.
- The no-cancellation result depends on jams being independent of the requested setting. Setting-dependent errors, such as mask misalignment or detector nonlinearity, are not covered. These are the more worrying systematics in real experiments, so this should not be presented as a general robustness theorem.
- In real devices, looped paths and boundary effects can give nonzero I3 within standard quantum theory. `Result` detects "not pairwise in the set of open slits", which is not automatically a failure of the Born rule.

**Novelty searches**
I ran six searches, covering:
- Sorkin parameter with faulty shutters or blocking errors
- noise or decoherence hiding third-order interference
- Möbius coefficients under random restriction or stuck-at faults
- higher-order epistasis with failed perturbations
- triple-slit error analysis
- Harsanyi dividends under random player failure

None returned this theorem or the linear bound. This is a limited search. I could not read the body of 0909.4787 (the PDF text did not extract), and I read only the abstracts of gr-qc/9401003 and 1007.4193. The rest I know only from search summaries. The underlying Möbius fact may exist as folklore.

Closest related work:
- https://arxiv.org/abs/gr-qc/9401003: Sorkin's hierarchy of sum rules. The abstract has nothing on faults.
- https://arxiv.org/abs/1007.4193: three-slit bound below 10⁻² of two-path interference. The abstract has no fault analysis.
- https://arxiv.org/pdf/0909.4787: structure of models with no third-order interference. This is the likeliest place for the "I3 = 0 means pairwise" ingredient.
- https://arxiv.org/html/0811.2068v1.pdf: triple-slit systematics. Mask leakage combined with misalignment can create a false nonzero signal. This is the opposite concern to hiding a real one.
- https://ar5iv.arxiv.org/html/1103.0121: multi-order interference is generally nonzero in realistic devices.
- https://arxiv.org/pdf/1911.12953: atomic test of higher-order interference, including blocker combinations and detector nonlinearity.
- https://arxiv.org/pdf/2402.13952: random restrictions of low-degree functions. It is related in technique but is a different result.
- https://arxiv.org/html/2305.09204: Möbius interactions as a unique representation of set functions. It has no failure model.

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I'll work through this by reading only; I have not compiled it.

## Bottom line

- **What is proved:** some `World` satisfies `Hypothesis`, some `World` does not, plus helper lemmas.
- **`Result` is only a definition.** No theorem says it holds for any world, or that `Hypothesis w → Result w`.
- **`Result w` is equivalent to `Hypothesis w`** for every `w` (my paper argument below, not in the file). The jamming clause adds a quantitative robustness statement, but doesn't change which worlds qualify.

## Definitions

**`World`.** This consists of natural numbers `nPaths` and `nOut` (either may be 0) and a real `prob S o` for every set `S` of paths and outcome `o`, such that:
- every value is ≥ 0
- `prob ∅ o = 0` for every `o`
- for each `S`, the sum over outcomes is ≤ 1

Nothing else is required. There is no Born rule, no monotonicity in `S`, and no relation between different nonempty `S`. If `nOut = 0`, all three conditions hold trivially.

**`I2`.** P(A∪B) − P(A) − P(B), for arbitrary `A` and `B`, including overlapping ones. It is never used.

**`I3`.** P(A∪B∪C) − P(A∪B) − P(B∪C) − P(A∪C) + P(A) + P(B) + P(C), also for arbitrary sets. Without disjointness it need not measure interference: `I3(A,A,A) = P(A)`.

**`Hypothesis w`.** There exist sets `A`, `B`, `C` and one outcome `o` such that the sets are pairwise disjoint and `I3 ≠ 0`.
- Either sign counts, and there is no minimum size.
- Nonemptiness is not stated, but it is forced: if any of the sets is empty, `blocked` makes `I3 = 0`.
- It is therefore false whenever `nPaths ≤ 2` or `nOut = 0`.
- Its negation says only that third-order terms vanish. It does not say the world is quantum.

**`effective φ S`.** The slits jammed open, plus the working slits that are in `S`. If nothing is jammed, this is `S`. Requesting `∅` can still leave slits open.

**`faultyRate w μ S o`.** Σ_φ μ(φ) · P(effective φ S, o), over all 3^nPaths jam patterns.
- The definition accepts any real weights `μ`; only `Result` requires a probability distribution.
- Jams may be arbitrarily correlated between slits, but `μ` cannot depend on the requested `S`.

**`pairRule c D S`.** c + Σ_{i∈S} Σ_{j∈S} D i j.
- `c` and `D` are arbitrary reals, so the rule may give negative values or values above 1.
- `D` need not be symmetric. For i ≠ j, only `D i j + D j i` matters.
- At `S = ∅` the value is `c`.

## What `Result w` says

> There exist an outcome `o` and a real δ > 0 such that, for every probability distribution `μ` on jam patterns, every real `c` and every real matrix `D`, there exists a set `S` (possibly empty) with δ · μ(no slit jammed) ≤ |faultyRate(S, o) − pairRule(S)|.

**Quantifier order**
- `o` and δ may depend on `w`, but not on `μ`, `c` or `D`.
- `c` and `D` may be tailored to `μ`, `o` and δ.
- `S` may depend on everything, so no single setting is claimed to work for all rules.
- The rule only has to fail at the one pixel `o`.

**Degenerate cases**
- **μ(no jam) = 0:** the inequality is 0 ≤ |…|, so any `S` works and nothing is asserted. This includes the case where some slit is always jammed.
- **μ(no jam) > 0:** the misfit is strictly positive, but may be tiny.
- **`nOut = 0`:** false, because there is no `o`.
- **`nPaths = 0`:** false. The only pattern is the empty function, which counts as "no jam" and has weight 1. The rate is 0, and `c = 0` fits exactly.
- **`nPaths = 1` or `2`:** false. With no jams, a pairwise rule fits any data exactly.
- **Size of δ:** it has no stated lower bound. It can never exceed 1/2, since with no jams the constant rule `c = 1/2` misses by at most 1/2.

It concerns exact probabilities only. There is no sampling error, finite data or detector noise.

## Why `Result w ↔ Hypothesis w`

**`Result → Hypothesis`.** Put all of `μ` on "no jam", so `faultyRate = prob`. `Result` then says no pairwise rule fits `prob(·, o)` exactly. If every disjoint `I3` vanished at `o`, then, since P(∅) = 0, a pairwise rule would fit exactly.

**`Hypothesis → Result`.**
1. Write P(S, o) = Σ_{T⊆S} a_T. `Hypothesis` at `o` means some a_T ≠ 0 with |T| ≥ 3. Choose such a `T` of largest size.
2. The corresponding coefficient of `faultyRate` is a_T · μ(no slit in T is jammed), whose absolute value is at least |a_T| · μ(no jam).
3. Pairwise rules have zero coefficient at `T`. The coefficient of the difference is a signed sum of 2^|T| misfits, so one misfit is at least |a_T| · μ(no jam) / 2^|T|.
4. Hence δ = |a_T| / 2^|T| works.

## What is proved

- **`p3_I3`, `w3_I3`:** in `w3` (three slits, one outcome, probability 1 if all three are open and 0 otherwise), `I3({0},{1},{2}) = 1`.
- **`d01`, `d12`, `d02`:** those singletons are pairwise disjoint.
- **`sat`:** at least one world satisfies `Hypothesis`. The witness is hand-built, so this says nothing about nature.
- **`notAlways`:** at least one world fails `Hypothesis`. The witness `w0` has every probability equal to 0.

By the equivalence, `Result w3` is true (δ = 1/8 works and is optimal) and `Result w0` is false. The file states neither.

## Junk values

There are none that matter. The code has no division, natural-number subtraction, infinite sum, supremum or default value. All subtraction is in ℝ, all sums are finite, and empty sums are 0.

## Where the comments go beyond the code

- "Quantum measure" and the Born-rule claim about `I3` are commentary; neither is formalised.
- "Probabilities `μ`" in `faultyRate` is not enforced there, only in `Result`.
- "Background" and "contribution" suggest physically sensible quantities, but `c` and `D` are unconstrained. This makes `Result` stronger, because more rules must fail.
- The `Result` comment matches the formula, but does not mention that the claim is empty when μ(no jam) = 0.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.**
- The quantifiers agree. The pixel `o` and δ are fixed by the world, before μ, c and D are chosen. The setting S is chosen last.
- The English says that μ may be correlated between shutters, that it does not depend on the requested setting, and that the bound scales with the probability that no shutter jams.
- "Cannot hide" is slightly strong as a headline. When the no-jam probability is 0, the bound is 0 ≤ |…| and says nothing. The body does restrict the exclusion to a nonzero chance that all shutters work.
- The misfit is guaranteed only at one pixel and at some setting. The body says this, but the headline does not.
- δ = |mob f T| / 2^|T| can be arbitrarily small. The result concerns exact probabilities, not finite data.

**FROM_WILD.** This is a judgement call, and I applied the "if unsure, answer NO" rule.
- *In favour of YES:* the hypothesis is logically necessary. Result fails in every world without third-order interference, and the uniform bound over all correlated jam distributions is more than a literal rewording.
- *Against, restatement:* Result is equivalent to Hypothesis, as both the author's `reverse` and the blind reader note. With μ concentrated on "no jam", Result says that no pairwise rule fits the rates at some pixel. That is the standard reformulation of a nonzero third-order term.
- *Against, generic mathematics:* everything added beyond that is a fact about arbitrary real set functions.
  - Write the rate as a multilinear polynomial in the open/closed variables. A jam substitutes a constant for a variable.
  - Substitution cannot create a monomial larger than those already present. A maximal monomial T therefore survives with its coefficient multiplied by P(no slit in T jams).
  - Dividing by the 2^|T| terms of the alternating sum gives δ.
- *Against, nothing special about order three:* the same argument works with "3" replaced by any order k and "pairwise" by "degree below k". For example, it shows that jams cannot hide ordinary two-path interference from an additive rule. The failure of the Born rule enters only as "some coefficient of degree at least 3 is nonzero".
- *Against, no new physics:* there is no new consequence for dynamics, correlations or post-quantum structure. The result is a robustness lemma for the test that defines the hypothesis.

**NOVELTY.** I ran four searches, one of them extended. I worked from search results and summaries and did not read the papers in full. The topics were:
1. Sorkin parameter with imperfect shutters, blocking errors or random faults.
2. Sorkin hierarchy, pairwise reduction and Möbius inversion.
3. k-additive set functions, the Möbius transform and random-subset noise.
4. Third-order interference with correlated shutter failures and a lower bound on pairwise misfit.

None returned this theorem or a bound of the form δ · P(no jam). NOT FOUND means only that these searches did not find it. I did not search the literature on random restrictions of Boolean functions, where the mathematical core is most likely to appear.

The ingredients are known:
- **Pairwise reduction:** the results include the identity that, without third-order interference, an M-slit term equals the sum over pairs minus (M−2) times the sum over singles. This is the core of the `pair_of_I3` step. Background: https://arxiv.org/pdf/0909.4787 and https://arxiv.org/pdf/1403.4147
- **k-additivity:** set functions whose Möbius transform vanishes above size k are standard, as is their polynomial representation. https://arxiv.org/pdf/0711.2114 and https://arxiv.org/pdf/0711.2112
- **Higher-order interference models and tests:** https://arxiv.org/pdf/1308.2822 , https://arxiv.org/pdf/1911.12953 and https://arxiv.org/pdf/1510.03860
- **Apparent third-order terms from realistic devices:** https://ar5iv.arxiv.org/html/1103.0121 . This is a different mechanism from jammed shutters. It is also a practical caveat: if opening one slit changes the others' contributions, a pairwise misfit need not mean the Born rule fails.

**Recommendation:** do not keep it as a consequence of the wild hypothesis. It is a correct, tidy robustness lemma and could be kept as a supporting remark about three-slit tests, ideally stated for general order k.
