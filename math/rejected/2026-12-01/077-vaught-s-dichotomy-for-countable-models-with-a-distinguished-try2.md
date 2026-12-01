# Vaught's dichotomy for countable models with a distinguished element

- Hypothesis: #77 Vaught conjecture ([file](../../hypotheses/077-vaught-conjecture.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [077-vaught-s-dichotomy-for-countable-models-with-a-distinguished-try2.lean](077-vaught-s-dichotomy-for-countable-models-with-a-distinguished-try2.lean)

## Result
Let T be a complete first-order theory in a countable language. Consider countable models of T with one chosen element, and count them up to isomorphisms that send the chosen element to the chosen element. Equivalently, count the countable models of the theory T(c), where c is one new constant symbol. Then this count is either at most ℵ₀ or exactly 2^ℵ₀.

T(c) is usually not complete. Its completions are exactly the complete 1-types of T, and there can be 2^ℵ₀ of them. So the direct approach would be to apply Vaught's conjecture to each completion and add up the counts. That approach needs two things Mathlib does not have: the perfect-set dichotomy for type spaces, and the ZFC upper bound of 2^ℵ₀ on the number of countable models of each completion. The argument below needs neither. It works only through the map that forgets the chosen element.

## How it follows from the hypothesis
1. **The forgetful map.** Sending (M, a) to M respects isomorphism. So it gives a map F from pointed classes to model classes (`forgetPoint`).
2. **F is onto.** Models in Mathlib's `ModelType` are nonempty, so every model M has some element x, and (M, x) maps to M (`forgetPoint_surjective`). So #classes ≤ #pointed.
3. **Isomorphism can be read off the quotient.** If two models have the same class, they are isomorphic. The proof lifts the predicate "N is isomorphic to M" to the quotient (`rel_respect`, `iso_of_mk_eq`), so no equivalence-closure machinery is needed.
4. **Each fiber of F is countable.** Fix a representative M. If (N, c) lies over the class of M, step 3 gives an isomorphism e : N ≅ M, and e is a pointed isomorphism from (N, c) to (M, e c). So the fiber is contained in the image of M under x ↦ [(M, x)]. M is countable, so the fiber is countable (`fiber_countable`).
5. **Counting bound.** Steps 1 and 4 give #pointed ≤ #classes · ℵ₀, using `Cardinal.mk_le_mk_mul_of_mk_preimage_le`.
6. **Apply the hypothesis to T.**
   - If #classes ≤ ℵ₀, then #pointed ≤ ℵ₀ · ℵ₀ = ℵ₀.
   - If #classes = 𝔠, then #pointed ≤ 𝔠 · ℵ₀ = 𝔠 by step 5, and #pointed ≥ 𝔠 by step 2. So #pointed = 𝔠.

## Why the hypothesis is needed
In ZFC, Morley's theorem allows a complete theory to have exactly ℵ₁ countable models while ℵ₁ < 2^ℵ₀. By steps 2 and 5, such a theory would also have exactly ℵ₁ pointed models, which contradicts the Result. So the Result fails for any counterexample to Vaught's conjecture, and it cannot be proved without the Hypothesis. In the proof, the Hypothesis is applied to T in step 6. That is the only place where the gap between ℵ₀ and 𝔠 is closed. The upper bound in the 𝔠 case also comes from the Hypothesis, not from a separate ZFC counting argument.

```lean
open FirstOrder FirstOrder.Language in
/-- Countable models of `T` together with a distinguished element. -/
def PointedCountableModel {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Σ M : CountableModel T, M.1

open FirstOrder FirstOrder.Language in
/-- Isomorphism of pointed models: an `L`-isomorphism sending point to point. -/
def PointedIsoRel {L : FirstOrder.Language.{0, 0}} (T : L.Theory)
    (P Q : PointedCountableModel T) : Prop :=
  ∃ f : P.1.1 ≃[L] Q.1.1, f P.2 = Q.2

/-- Isomorphism classes of countable pointed models of `T`. -/
def PointedModelClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) : Type 1 :=
  Quot (PointedIsoRel T)

open FirstOrder FirstOrder.Language in
/-- For a complete theory in a countable language, the number of countable models with a
distinguished element (equivalently, countable models of `T` with one new constant),
counted up to point-preserving isomorphism, is at most countable or exactly continuum. -/
def Result : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete →
      Cardinal.mk (PointedModelClasses T) ≤ Cardinal.aleph0 ∨
      Cardinal.mk (PointedModelClasses T) = Cardinal.continuum
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement and the Lean `Result` say the same thing. For a complete theory T in a countable language, count countable pointed models (carrier in `Type 0`) up to isomorphisms that preserve the point. The count is either at most ℵ₀ or exactly 𝔠. Mathlib requires `ModelType` to be nonempty, and the "T(c)" restatement is a correct gloss. One overstatement: the English says Morley's theorem "allows" exactly ℵ₁ models. Morley only shows the infinite count is ℵ₀, ℵ₁ or 2^ℵ₀; he does not show that ℵ₁ actually occurs. This affects only the commentary, not the claim.
- **From the wild part: no.** The Result just restates the Hypothesis.
  - The proof's own steps 2 and 5 give #classes ≤ #pointed ≤ #classes·ℵ₀. So the two counts are equal whenever either is infinite, and both are at most ℵ₀ otherwise.
  - Because of that, Result ⇔ Hypothesis follows directly by cardinal arithmetic, in both directions. Here is the converse: if #pointed ≤ ℵ₀ then #classes ≤ ℵ₀. If #pointed = 𝔠 then #classes ≤ 𝔠 and #classes·ℵ₀ ≥ 𝔠, so #classes = 𝔠.
  - The "why the hypothesis is needed" section really just says this equivalence again. Vaught's conjecture is used in full, but only to move the dichotomy across a map with countable fibers. Nothing new is gained.
- **Novelty: known.** It is a standard fact that Vaught's conjecture is robust under naming finitely many constants and under passing to incomplete countable theories such as T(c). Counting models whose isomorphism classes differ by at most a factor of ℵ₀ is routine.
  - Search run: "Vaught's conjecture adding constants equivalent incomplete theories number of countable models pointed". It found no paper about this exact pointed variant, which is expected for something this trivial. The general conjecture and Morley's ℵ₀/ℵ₁/2^ℵ₀ trichotomy are covered by the sources below.
- **Verdict:** not worth keeping. It is the Hypothesis again, multiplied by ℵ₀.

Sources:
- [Vaught conjecture – Wikipedia](https://en.wikipedia.org/wiki/Vaught_conjecture)
- [The number of countable models of first-order theories (arXiv 2508.06854)](https://arxiv.org/html/2508.06854v1)
- [Distinguishing Models by Formulas and the Number of Countable Models (arXiv 1301.0994)](https://arxiv.org/pdf/1301.0994)
