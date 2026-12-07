# In a CPT-mirror universe, entropy grows with distance from the Bang in both time directions, and the Bang is the only moment of zero size

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-entropy-grows-with-distance-from-th-try3.lean](050-in-a-cpt-mirror-universe-entropy-grows-with-distance-from-th-try3.lean)

## Result
Assume the universe and its pre-Bang partner form a CPT-symmetric pair. Then two things hold for the whole two-sided history, not only for our side.

1. **Arrow of time.** Entropy depends only on how far a moment is from the Bang, and it never decreases as that distance grows. If |τ₁| ≤ |τ₂|, then S(τ₁) ≤ S(τ₂). So the Bang is the global entropy minimum of all of time. A "low-entropy past" becomes a theorem instead of a boundary condition. On the far side, entropy falls as conformal time runs toward the Bang, which means the thermodynamic arrow points backward there.
2. **Size.** The scale factor is zero exactly at τ = 0 and nowhere else. The pre-Bang branch never collapses or bounces through a second zero-size moment.

## How it follows from the hypothesis
1. Entropy is even under the reflection: S(−τ) = S(τ). Splitting into the cases |τ| = τ and |τ| = −τ gives S(|τ|) = S(τ) for every τ (lemma `entropy_abs`).
2. The second law in `World` only covers τ ≥ 0. Both |τ₁| and |τ₂| lie in that range, so |τ₁| ≤ |τ₂| gives S(|τ₁|) ≤ S(|τ₂|).
3. Rewriting with step 1 turns this into S(τ₁) ≤ S(τ₂). Taking τ₁ = 0 shows the Bang is the global minimum. Taking both times negative shows that before the Bang, entropy is antitone in τ.
4. The scale factor is odd: a(−τ) = −a(τ). Suppose a(τ) = 0 with τ < 0. Then −τ > 0, so 0 < a(−τ) = −a(τ) = 0, which is a contradiction. For τ > 0, a(τ) > 0 by the World axioms. Together with a(0) = 0, the Bang is the unique zero.

## Why the hypothesis is needed
`World` imposes the second law only after the Bang and leaves the pre-Bang branch unconstrained. Without the mirror, entropy before the Bang can be anything. The counterexample takes the CPT toy world and sets entropy to S(τ) = τ. That is monotone for τ ≥ 0, so every World axiom holds. But S(−1) = −1 < 0 = S(0) even though |0| ≤ |−1|, so the Bang is not the entropy minimum and the arrow of time does not reverse. Only the mirror relation S(−τ) = S(τ) carries the second law across the Bang and forces the arrow to point away from it on both sides.

```lean
def Result (w : World) : Prop :=
  (∀ τ₁ τ₂ : ℝ, |τ₁| ≤ |τ₂| → w.entropy τ₁ ≤ w.entropy τ₂) ∧
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The two headline claims match Result. Result says that if |τ₁| ≤ |τ₂| then S(τ₁) ≤ S(τ₂), and that a(τ) = 0 exactly when τ = 0. The English text goes further than that:
  - It says "a low-entropy past becomes a theorem instead of a boundary condition." It does not. That the Bang is the entropy minimum on our side already follows from `second_law`, which makes entropy monotone on τ ≥ 0, so S(0) ≤ S(τ) there. The mirror just copies that fact onto the τ < 0 side. A low *value* of S(0) is never derived.
  - The words "never collapses or bounces" are stronger than "has no second zero." Nothing in Result rules out a bounce.
  - "The thermodynamic arrow points backward" reads physics into a statement that is only about monotonicity.
  Because of these, MATCH is NO.
- **FROM_WILD:** The hypothesis is a three-part equation-level assumption: a is odd, densities are mirrored under conj, and S is even. Result follows from it by elementary real analysis:
  - A function that is even and monotone on [0,∞) is monotone in |τ|.
  - If a is odd, a(0) = 0, and a > 0 on (0,∞), then 0 is its only zero.
  The density/C-conjugation part, which is the "antimatter universe" content, is never used. Neither is anything about neutrinos or dark matter. So the claim actually tested, an even S(τ) = S(−τ), is close to a restatement of "entropy is mirror-symmetric." The physics of CPT does no work in the proof.
- **NOVELTY:** Both conclusions are stated in the source literature. Boyle, Finn and Turok (2018) say the thermodynamic arrow of time points away from the Bang in both directions. The odd scale factor a(−τ) = −a(τ) is the defining symmetry of their model. Boyle and Turok (2021) develop the arrow-of-time explanation further.
  - Search used: "Boyle Finn Turok CPT-symmetric universe scale factor odd conformal time entropy increases away from bang both directions arrow of time".
- **Verdict:** Do not keep it. It is a trivial consequence of an assumed symmetry, the English overstates it, and the result is already explicit in the original paper.

Sources:
- [arXiv:1803.08928 – CPT-Symmetric Universe](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [arXiv:2109.06204 – Two-Sheeted Universe, Analyticity and the Arrow of Time](https://www.arxiv.org/abs/2109.06204)
- [Manchester slides (a(−t) = −a(t))](https://indico.hep.manchester.ac.uk/static/5326/contributions/402-15-0-slides)
