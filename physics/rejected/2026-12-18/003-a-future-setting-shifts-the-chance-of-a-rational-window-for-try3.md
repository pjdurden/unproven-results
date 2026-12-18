# A future setting shifts the chance of a rational window for the hidden state

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [003-a-future-setting-shifts-the-chance-of-a-rational-window-for-try3.lean](003-a-future-setting-shifts-the-chance-of-a-rational-window-for-try3.lean)

## Result
Suppose a hidden-state account of a two-wing quantum experiment is retrocausal. Then there is a concrete, finite test that shows it. For some open interval (q, r) with rational endpoints and some change of one future measurement setting (the other setting and the complete past held fixed), the change strictly raises the chance that the hidden state lies in (q, r). This happens on a set of complete pasts with positive probability.

So the influence of a future setting is never hidden inside the full law of the hidden state in a way that no simple question picks up. It always shows as a strict, signed shift in the probability of a rational-window event, and that shift has a definite direction.

## How it follows from the hypothesis
1. The hypothesis gives settings (a, a', b) or (a, b, b') for which the two counterfactual laws `hidden a b o` and `hidden a' b o` (or `hidden a b' o`) do not agree for almost every past o.
2. Suppose the result fails for that pair. Take any rational q, r. The set of pasts where the window chance is strictly smaller under the first setting is null, and so is the set where it is strictly smaller under the second. Rewriting each null set with `ae_iff` gives two almost-sure inequalities. By antisymmetry, the two window chances are equal for almost every past.
3. ℚ × ℚ is countable, so `ae_all_iff` gives a single null set of pasts. Outside it, the two laws give the same mass to every rational open interval.
4. A locally finite measure on ℝ is determined by its values on rational open intervals (`Real.measure_ext_Ioo_rat`), and the laws are probability measures because the kernels are Markov. So the two laws are equal for almost every past, which contradicts step 1.
5. Step 2 shows that one of the two strict inequalities has positive probability. If it is the reversed one, swapping the roles of the two settings gives the form stated in the Result.

## Why the hypothesis is needed
Take the world `mkW` in which the hidden law is the same Dirac measure for every setting. Then each set {o | chance under one setting < chance under the other} is the set {o | x < x}, which is empty. It has probability zero, so the Result fails (`needs`). The converse also holds (`reverse`): a positive-probability strict shift of a window chance rules out almost-sure equality of the counterfactual laws. So the Result is an equivalent, operational form of the retrocausal claim, reduced to countably many yes/no questions about the hidden state.

```lean
open MeasureTheory ProbabilityTheory

/-- Some single change of one future setting, with the other setting and the complete
past held fixed, strictly raises the chance that the hidden state lies in a rational
window `(q, r)`, on a set of pasts of positive probability. -/
def Result (w : World) : Prop :=
  ∃ q r : ℚ,
    (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      0 < w.past {o | w.hidden a b o (Set.Ioo (q : ℝ) r)
                        < w.hidden a' b o (Set.Ioo (q : ℝ) r)}) ∨
    (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      0 < w.past {o | w.hidden a b o (Set.Ioo (q : ℝ) r)
                        < w.hidden a b' o (Set.Ioo (q : ℝ) r)})
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The Lean `Result` is an existence statement. It says that for some rational q < r and some single change of one setting, with the other setting and the past held fixed, {o | hidden(a,b,o)(q,r) < hidden(a′,b,o)(q,r)} has positive `past`-measure. That much of the English is accurate. But the English goes further in three ways.
- It says there is "a concrete, finite test that shows it." The hidden state is unobservable. `agrees` only constrains the mixture over `choose` and `respond`. Nothing in `Result` says the window probability can be estimated, measured or tested. Calling it "operational" or a "test" is an empirical claim the formal statement doesn't make, and it contradicts the hypothesis's own status ("currently untestable").
- It says the shift "has a definite direction." That is only an artefact of being free to swap a and a′. It is not a physical sign.
- It puts the converse (`reverse`) and "equivalent operational form" into the claim. Those are not part of `Result`.

**FROM_WILD.** The proof uses only one thing about the hypothesis: two Markov kernels differ on a non-null set of pasts. From that it gets "some rational interval has strictly different mass, with one sign, on a positive-measure set." This is standard measure theory:
- rational open intervals form a countable π-system that generates the Borel sets (`Real.measure_ext_Ioo_rat`);
- `ae_all_iff` handles the countable intersection;
- antisymmetry does the rest.

None of the physics is used: not the Minkowski causal structure (`Precedes` / `Spacelike`), not the Born rule (`agrees`), not `LocallyCausal` or `FreeSettings`. The same statement holds for any two kernels ℝ → ℝ indexed by anything. "Retrocausality" here is just a label on "the kernel depends on its index." The authors themselves say `Result` is equivalent to `Hypothesis`, which makes it a restatement in countable form. It is not a consequence of the wild part.

**NOVELTY.** This is textbook uniqueness of measures (π–λ / Dynkin, with a countable generating π-system on ℝ) applied pointwise under a.e. quantifiers. The physics content is the retrocausal reading of Bell (Price 2010, arXiv:1002.0906). The Result adds nothing to that.

**Searches.** I ran one standard search: "probability measures on R determined by rational open intervals π-system countable generating uniqueness kernel almost everywhere equality". It returned the standard π-system / Dynkin uniqueness material. No source in the results spells out the rational-interval or a.e. version explicitly, but it follows directly from that standard result and is a known Mathlib lemma.

**Verdict: not worth keeping.** It's a tautological repackaging, and the English overstates it with testability language.

Sources:
- [Pi-system (Wikipedia)](https://en.wikipedia.org/wiki/Pi-system)
- [Dynkin system (Wikipedia)](https://en.wikipedia.org/wiki/Dynkin_system)
- [Section 3: The π-λ Theorem](https://jjdavidson.github.io/notes/measure-theory/pi-lambda.html)
- [Probability Tidbits 3 – Pi Systems](https://oneraynyday.github.io/math/2022/08/23/Pi-Systems)
- [MA40042 Measure Theory notes](https://mpaldridge.github.io/assets/pdf/ma40042-notes-08.pdf)
- [Price 2010, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
