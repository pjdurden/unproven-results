# Assuming Furstenberg's conjecture, ×2, ×9 ergodic measures are finitely supported or at most twice Lebesgue measure

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-14
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
- Lean: [096-assuming-furstenberg-s-conjecture-2-9-ergodic-measures-are-f.lean](096-assuming-furstenberg-s-conjecture-2-9-ergodic-measures-are-f.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Suppose μ is invariant under x ↦ 2x and x ↦ 9x, and ergodic for the joint action of these two maps. Then one of two things holds:
- μ is supported on a finite set, or
- μ(A) ≤ 2·Leb(A) for every Borel set A. In that case μ is absolutely continuous with density at most 2, so it gives no mass to any Lebesgue-null fractal.

The ×2, ×9 problem is a separate rigidity question. The pair (2, 9) generates a smaller multiplicative semigroup than (2, 3), so a ×2, ×9 invariant measure need not be ×3 invariant. The Hypothesis therefore cannot be applied to μ directly.

## How it follows from the hypothesis
1. Each map ×n is continuous, so it is measurable. Composition gives ×b ∘ ×a = ×(ba). Taking preimages, ×3⁻¹(×3⁻¹ A) = ×9⁻¹ A and ×3⁻¹(×2⁻¹ A) = ×2⁻¹(×3⁻¹ A).
2. Define ν = ½(μ + (×3)₊μ), so that ν(A) = ½(μ(A) + μ(×3⁻¹A)). Then ν is a probability measure.
3. ν is ×2 invariant. Because ×2 and ×3 commute and μ is ×2 invariant, ν(×2⁻¹A) = ½(μ(×2⁻¹A) + μ(×2⁻¹×3⁻¹A)) = ½(μ(A) + μ(×3⁻¹A)).
4. ν is ×3 invariant. Because μ is ×9 invariant, ν(×3⁻¹A) = ½(μ(×3⁻¹A) + μ(×9⁻¹A)) = ½(μ(×3⁻¹A) + μ(A)).
5. ν is jointly ×2, ×3 ergodic. A set S that is invariant under ×2 and ×3 is also invariant under ×9 = ×3∘×3. Ergodicity of μ then gives μ(S) = 0 or μ(Sᶜ) = 0. Since ×3⁻¹S = S and ×3⁻¹Sᶜ = Sᶜ, the same holds for ν(S) or ν(Sᶜ).
6. Apply the Hypothesis to ν.
   - If ν is Lebesgue measure, then μ(A) ≤ μ(A) + μ(×3⁻¹A) = 2ν(A) = 2·Leb(A).
   - If ν(Fᶜ) = 0 for a finite set F, then μ(Fᶜ) + μ(×3⁻¹Fᶜ) = 0, which forces μ(Fᶜ) = 0.

## Why the hypothesis is needed
Without the Hypothesis, no known argument rules out a jointly ergodic ×2, ×9 measure with infinite support that is singular, for example one carried by a Lebesgue-null fractal. Excluding such measures is the ×2, ×9 analogue of Furstenberg's problem, which is open. Rudolph–Johnson type results only cover the positive-entropy case, and neither Mathlib nor an elementary argument bounds μ by Lebesgue measure. The averaging step turns any such μ into a ×2, ×3 ergodic measure ν with μ ≤ 2ν. The Hypothesis is the only ingredient that then identifies ν, and through ν it controls μ.

```lean
open MeasureTheory

/-- `μ` is ergodic for the joint ×2, ×9 action: every measurable set that is
invariant under both maps is null or conull. -/
def JointlyErgodic29 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 9 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Every ×2, ×9 invariant, jointly ergodic probability measure on the circle is
bounded by twice Lebesgue measure, or is supported on a finite set. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 9) μ μ →
    JointlyErgodic29 μ →
    ((∀ s : Set UnitAddCircle, MeasurableSet s → μ s ≤ 2 * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says the same thing as `Result`: μ is ×2, ×9 invariant, ergodic for the joint action, a probability measure, and either μ(A) ≤ 2·Leb(A) for every Borel A or μ is supported on a finite set. The remark that μ is absolutely continuous with density at most 2 just restates the first case. It adds nothing new. The remark that the Hypothesis cannot be applied to μ directly is correct and is not a claim inside `Result`.
- **From the wild part.** The ×2, ×9 measure-rigidity problem is open. 2 and 9 are multiplicatively independent, so (2, 9) is a non-lacunary pair, and Rudolph–Johnson only covers the positive-entropy case. Without the Hypothesis nothing known rules out a singular, zero-entropy, jointly ergodic ×2, ×9 measure with infinite support. The averaging step ν = ½(μ + (×3)₊μ) produces a measure that really is ×2, ×3 invariant and ergodic, and the Hypothesis is applied to it in full, not to an instance where the answer is already known. So the result genuinely depends on the conjecture.
- **Hostile reservations (why it is weak, though it passes):**
  1. The averaging trick is one line and folklore-level: when one generating set's semigroup sits inside another's with finite index, the conjecture transfers between them. The content is a routine corollary, not a new idea.
  2. The conclusion is weaker than what the argument actually gives. If ν is Lebesgue, μ ≪ Leb and μ is ×2 invariant. Lebesgue is the only absolutely continuous ×2-invariant probability measure (×2 is exact), so μ = Leb. The "≤ 2·Leb" bound is a weaker version of that consequence. The formalisation chose a weaker conclusion, likely because it was easier to prove in Lean.
  3. The real takeaway is that "Furstenberg for (2, 3) implies Furstenberg for (2, 9)". That kind of reduction is generally taken for granted in surveys, which state the conjecture for every non-lacunary semigroup.
- **Novelty.** I ran one search: "Furstenberg conjecture ×2 ×9 invariant measure reduction to ×2 ×3 averaging non-lacunary semigroup". It found the standard background (Rudolph's entropy paper, the Bourgain–Lindenstrauss–Michel–Venkatesh paper on semigroups of polynomial growth, the Einsiedler–Fish counterexamples to an infinitesimal version) and no explicit write-up of this ×2, ×9 to ×2, ×3 averaging reduction. I record it as NOT FOUND, but it is very likely folklore.
- **Verdict:** keep only as a minor, honest conditional corollary. It is not significant, and the conclusion should be strengthened to μ = Lebesgue.

Sources:
- [Rudolph, ×2 and ×3 invariant measures and entropy (ETDS)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/64243AD8323B37089540F911F8CC77EB/S0143385700005629a.pdf/2-and-3-invariant-measures-and-entropy.pdf)
- [Bourgain–Lindenstrauss–Michel–Venkatesh, Rigidity of measures invariant under the action of a multiplicative semigroup of polynomial growth on 𝕋](https://ar5iv.arxiv.org/html/0804.3586)
- [Einsiedler–Fish, Counterexamples to an infinitesimal version of the Furstenberg conjecture](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/counterexamples-to-an-infinitesimal-version-of-the-furstenberg-conjecture/820429A09AC434119E4D51354D94692B)
- [arXiv 2110.05989 (source cited in the hypothesis)](https://arxiv.org/pdf/2110.05989)

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
This is a plain reading of the Lean as written. Nothing here comes from running it.

## What the file actually does

It **asserts nothing**. All it contains are `def`s of propositions: there is no `theorem`, `axiom` or `sorry`. `Hypothesis` and `Result` are names for statements, and nothing claims either one is true or that one implies the other. Below is what each `Prop` *says*.

## Shared setup

- **`UnitAddCircle`** is `AddCircle (1 : ℝ)`, the quotient ℝ/ℤ. It is nonempty. Its measurable sets are the Borel sets of the quotient topology.
- **`volume`** comes from Mathlib's `MeasureSpace` instance on `AddCircle T`. It is Haar measure scaled to total mass `T`. With `T = 1` that makes it Lebesgue measure on [0,1) carried over to the circle, with `volume univ = 1`. So the scaling is not a junk value here.
- **`timesN n x = n • x`** is repeated addition, so x mod 1 ↦ n·x mod 1. It is defined for every `n : ℕ`, including `n = 0` (the constant map to 0) and `n = 1` (the identity). Only `n = 2, 3, 9` are used, so those edge cases never come up. The map is continuous and therefore measurable.
- **No junk values appear**: there is no division, no natural-number subtraction, no `default`, no empty type. Measures take values in `ℝ≥0∞`, so `2 * volume s` is ordinary extended arithmetic and is finite here.
- **`MeasurePreserving f μ μ`** means two things: `f` is measurable, and the pushforward `map f μ` equals `μ`. In other words, μ(f⁻¹(A)) = μ(A) for every measurable A.
- **`IsProbabilityMeasure μ`** means `μ univ = 1`.
- **`μ = volume`** is equality of measures, which in Mathlib is the same as agreeing on every measurable set.
- **`∃ F : Finset _, μ (↑F)ᶜ = 0`** says μ gives zero mass to everything outside some finite set F. F cannot be empty, because then μ(univ) = 0, which contradicts μ(univ) = 1. So this means "μ is concentrated on a nonempty finite set."

## `JointlyErgodic23 μ`

For every set s ⊆ ℝ/ℤ, if s is measurable, **exactly** equal to its preimage under x ↦ 2x, and **exactly** equal to its preimage under x ↦ 3x, then μ(s) = 0 or μ(sᶜ) = 0.

Things to notice:
- Invariance is strict set equality, not "equal up to a μ-null set." That is the same convention as Mathlib's `PreErgodic`. For a countable commutative semigroup of measure-preserving maps the two versions are equivalent, but the code only states the strict one.
- The definition makes no assumption about μ. If μ is the zero measure it holds trivially. In this file it is only ever used together with `IsProbabilityMeasure`.

## `Hypothesis`

For every measure μ on the Borel sets of ℝ/ℤ, if all of the following hold:
1. μ is a probability measure,
2. μ is invariant under ×2,
3. μ is invariant under ×3,
4. every Borel set that is exactly invariant under both ×2 and ×3 has μ-measure 0 or 1,

then **either** μ is exactly Lebesgue measure, **or** μ is concentrated on some finite set.

This is a faithful statement of Furstenberg's ×2 ×3 conjecture in its ergodic form. That conjecture is **open**.

## `JointlyErgodic29 μ`

This is the same as `JointlyErgodic23` with ×9 in place of ×3. A set fixed by ×2 and ×3 is also fixed by ×9 (since ×9 = ×3∘×3). So `JointlyErgodic29` tests at least as many sets, and **`JointlyErgodic29 μ → JointlyErgodic23 μ`**. The converse is not given.

## `Result`

For every Borel measure μ on ℝ/ℤ, if all of the following hold:
1. μ is a probability measure,
2. μ is invariant under ×2,
3. μ is invariant under ×9,
4. every Borel set exactly invariant under both ×2 and ×9 has μ-measure 0 or 1,

then **either** μ(s) ≤ 2·Lebesgue(s) for every Borel set s, **or** μ is concentrated on a finite set.

The ≤ is non-strict, and it only needs to hold for measurable sets.

## Points a charitable reader would miss

1. **The "≤ 2·Lebesgue" bound is not actually weaker than "= Lebesgue" under these hypotheses.** If μ ≤ 2λ, then μ is absolutely continuous with respect to λ. Lebesgue measure is ergodic for ×2 alone. A standard fact says that when a map preserves λ ergodically, the only invariant probability measure absolutely continuous with respect to λ is λ itself. So, given hypotheses 1–2, the first disjunct holds exactly when μ = volume. The constant 2 changes nothing: any constant C ≥ 1 would give an equivalent statement.

2. **So `Result` is the Furstenberg conjecture for the semigroup generated by 2 and 9.** That is the conjecture's exact form ("Lebesgue or finitely supported"), not a weakening of it. 2 and 9 are multiplicatively independent (log 2 / log 9 is irrational), so this is a genuine instance of the same open problem. I know of no proof. Rudolph–Johnson covers only measures with positive entropy, and nothing in these hypotheses rules out zero entropy.

3. **`Result` and `Hypothesis` don't follow from each other in any obvious way.**
   - `Result` covers a larger class of invariant measures: ×3-invariance implies ×9-invariance, but not the other way round.
   - `Result` assumes a stronger ergodicity condition: `JointlyErgodic29` implies `JointlyErgodic23`, but not the other way round.
   - Getting one statement from the other would take an argument about ergodic decomposition. Neither is visibly a corollary of the other.

4. **Ergodicity is needed for either conclusion to have a chance.** Without it, something like ½·Lebesgue + ½·δ₀ satisfies 1–3 but is neither Lebesgue nor finitely supported. It does satisfy μ ≤ 2λ? No: it fails, because of the atom at 0. With hypothesis 4 included, that mixture is excluded, since {0} and its complement are both invariant sets of positive measure.

5. **The finite-support branch is not empty.** For example, δ₀ satisfies every hypothesis of both statements. So the second disjunct is needed in both, and dropping it would make both statements false.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict:** not worth keeping. Result is the hypothesis restated for an index-2 subsemigroup, with a conclusion that looks weaker than it is.

**MATCH**
- The English has the same assumptions as the Lean: a probability measure, ×2 and ×9 invariant, jointly ergodic.
- It has the same two alternatives: μ(A) ≤ 2·Leb(A) for all Borel A, or finite support.
- The added remarks (absolute continuity, density at most 2, no mass on null sets) are immediate consequences, not overclaims.
- The write-up does fail to say that "≤ 2·Leb" already forces μ = Leb. Lebesgue measure is ergodic for ×2, so an absolutely continuous ×2-invariant probability measure must equal it. The factor 2 only reflects the averaging step.

**FROM_WILD**
- **In its favour:** the hypothesis is really used. It is applied to ν = ½(μ + (×3)₊μ), not to μ. Result is not a known theorem, because Rudolph–Johnson leaves the zero-entropy case open.
- **Why it still fails:** Result is equivalent to the hypothesis by an elementary argument, so it falls under "restatement". The converse (my own argument, not Lean-checked) goes as follows:
  1. Let μ be ×2, ×3 invariant and jointly ergodic, and let s be a ×2, ×9 invariant set.
  2. Then s ∩ ×3⁻¹s and s ∪ ×3⁻¹s are both ×2, ×3 invariant, so each has measure 0 or 1. Since μ(s) = μ(×3⁻¹s), this gives μ(s) ∈ {0, ½, 1}.
  3. So either μ is already ×2, ×9 ergodic, or μ = ½(μ₁ + (×3)₊μ₁), where μ₁ = 2μ|ₛ is ×2, ×9 ergodic.
  4. Apply Result to μ or μ₁. The bounded case gives Lebesgue measure, and the other case gives finite support. Either way the hypothesis holds for μ.
- So Result says nothing beyond the ×2, ×3 conjecture. The same averaging should work for any pair (2^a, 3^b) with a, b ≥ 1, so 9 is not special.

**NOVELTY**
- **The statement is not new.** It is the (2, 9) case of the standard conjecture for multiplicatively independent p, q. The hypothesis's own cited source, Tal's survey, states it in that generality (Conjecture 1.2, in atomless form). It also notes that adding ergodicity under the semigroup gives an equivalent conjecture.
- **A close analogue is published.** The same survey remarks that Rudolph's theorem for coprime p, q implies its validity for p^{m₁}q^{n₁}, p^{m₂}q^{n₂} when m₁n₂ − n₁m₂ ≠ 0. That is the same kind of transfer to powers, but for the theorem rather than the conjecture.
- **The implication itself was not found.** I found no source stating "×2, ×3 conjecture ⇒ ×2, ×9 conjecture" or the factor-2 bound. It is probably folklore, but I can't cite that, so I answered NOT FOUND. This should not be read as evidence of real novelty.

**Searches:** the conjecture for powers p^m q^n and finite-index subsemigroups; ×2, ×3 implying ×2, ×9 by averaging the ×3 pushforward; the multiplicatively independent form with Rudolph–Johnson; the generalized conjecture with finite index. I read search summaries and extracted quotes, not the full papers.

**URLs:**
- [Tal, survey (HTML)](https://arxiv.org/html/2110.05989v16)
- [Tal, survey (PDF; text could not be extracted)](https://arxiv.org/pdf/2110.05989)
- [Formulations of the ×2 ×3 conjecture](https://arxiv.org/pdf/2410.22701) (search result only)
- [×a and ×b empirical measures](https://arxiv.org/pdf/2205.06605) (search result only)
- [Multi-invariant measures on nilmanifolds](https://arxiv.org/pdf/1309.6223) (search result only; has a related finite-index statement for toral actions)
