# In a CPT-mirror universe, entropy cannot move in one time direction through the Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-entropy-cannot-move-in-one-time-dir-try2.lean](050-in-a-cpt-mirror-universe-entropy-cannot-move-in-one-time-dir-try2.lean)

## Result
Take any time window [−ε, ε] around the Bang, with ε > 0. Suppose that throughout this window, entropy runs in one direction of conformal time: it never decreases, or it never increases. Then entropy is exactly constant on the whole window and equals its value at the Bang.

It follows that no single global arrow of time can pass through the Bang while anything irreversible happens. A clock that sees the second law hold on both sides sees zero entropy production everywhere. This holds whichever way the clock runs. Our side has a second law that actually produces entropy, so the arrow of time must reverse at the Bang. Once the window covers all of ℝ, any universe whose entropy is monotone for all time has constant entropy.

## How it follows from the hypothesis
1. The hypothesis says entropy is mirror-symmetric about the Bang: S(−τ) = S(τ).
2. Fix ε > 0 and a time τ in [−ε, ε]. The points −τ and 0 also lie in [−ε, ε].
3. Case: entropy never decreases on the window.
   - If τ ≤ 0, then τ ≤ 0 ≤ −τ, so S(τ) ≤ S(0) ≤ S(−τ).
   - If τ ≥ 0, then −τ ≤ 0 ≤ τ, so S(−τ) ≤ S(0) ≤ S(τ).
4. Case: entropy never increases on the window. The same chains hold with the inequalities reversed.
5. In each of the four sub-cases, step 1 makes the two ends of the chain equal. That forces S(τ) = S(0).

## Why the hypothesis is needed
Consider the world `wArrow`. Its kinematics match the symmetric toy universe, and its entropy is S(τ) = τ. This entropy obeys the second law on our side and stays monotone straight through the Bang. On [−1, 1], however, S(1) = 1 ≠ 0 = S(0), so the Result fails.

The ordinary modelling assumptions (second law for τ ≥ 0, positive scale factor after the Bang) allow a universe whose single arrow of time continues smoothly through the Bang. The Result does not follow from them. It is the CPT-mirror condition, with entropy symmetric about the Bang, that rules out a one-way arrow with entropy production. The Result also uses no part of the hypothesis except the entropy mirror.

```lean
/-- In every window [-ε, ε] around the Bang, if entropy runs in one direction of time
(nondecreasing or nonincreasing), then it is constant there. -/
def Result (w : World) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (MonotoneOn w.entropy (Set.Icc (-ε) ε) ∨ AntitoneOn w.entropy (Set.Icc (-ε) ε)) →
    ∀ τ ∈ Set.Icc (-ε) ε, w.entropy τ = w.entropy 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The "Result" paragraph of the English is accurate: for every ε > 0, if S is nondecreasing or nonincreasing on [−ε, ε], then S equals S(0) everywhere on that window. The extending-to-ℝ remark also follows from it. The English then claims more than that. It says "Our side has a second law that actually produces entropy, so the arrow of time must reverse at the Bang." The Lean `Result` never assumes or concludes that entropy actually increases anywhere. `second_law` only asks for monotone entropy, which a constant function satisfies. The reversal conclusion needs an extra premise, non-constant entropy for τ > 0, which neither `Result` nor `Hypothesis` contains. The headline "entropy cannot move in one time direction through the Bang" also suggests a reversal claim that the Lean does not prove.
- **FROM_WILD:** `Result` uses only the third conjunct, S(−τ) = S(τ). The CPT content does no work: the odd scale factor, the C-conjugated densities, and conj, helicity, baryon and lepton numbers are all unused, as the writeup admits. What remains is a textbook fact: an even function that is monotone on a symmetric interval is constant there (S(τ) ≤ S(0) ≤ S(−τ) = S(τ)). Writing the hypothesis's entropy clause as "S is even" assumes the conclusion in all but name. Mirror-symmetric entropy already means entropy cannot run one way through 0. So this is a near-restatement of an encoding choice plus elementary real analysis, not a consequence of the physics in the CPT-mirror idea.
- **NOVELTY:** Physically, the claim that the thermodynamic arrow points away from the Bang on both sides is a stated feature of the Boyle–Finn–Turok picture. Boyle and Turok's 2021 two-sheeted-universe paper addresses it directly. Similar "Janus point" ideas (Carroll–Chen, Barbour) have the same two-arrow shape. Mathematically, "even + monotone ⇒ constant" is folklore. Search run: "CPT-symmetric universe Boyle Turok entropy increases away from Big Bang both directions arrow of time reverses".
- **Verdict:** Not worth keeping. It is a trivial lemma resting on a decorative use of the hypothesis, and the English overclaims a reversal the Lean does not establish.

Sources:
- [CPT-Symmetric Universe, arXiv:1803.08928](https://arxiv.org/pdf/1803.08928)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time, arXiv:2109.06204](https://www.arxiv.org/abs/2109.06204)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk 18040100](https://pirsa.org/18040100)
