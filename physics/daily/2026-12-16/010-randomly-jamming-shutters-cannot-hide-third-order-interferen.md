# Randomly jamming shutters cannot hide third-order interference: the misfit to every pairwise rule is at least a fixed constant times the chance that no shutter jams

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human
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
