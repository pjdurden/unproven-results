# A captured primordial hole gains mass, and its depth inside the core grows by more than its horizon radius

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-gains-mass-and-its-depth-inside-t-try2.lean](046-a-captured-primordial-hole-gains-mass-and-its-depth-inside-t-try2.lean)

## Result
In some star, a black hole already existed when the star's cloud began to collapse, and at some time t in the star's life:
- the hole is strictly heavier than it was at collapse onset, and
- the hole's **clearance** has grown by more than its horizon radius has. Clearance is the core radius minus the distance from the hole to the star's centre.

Written out:

(coreR(t) − sep(t)) − (coreR(onset) − sep(onset)) > 2G (m(t) − m(onset)) / c² > 0.

Its horizon grows, so the hole cannot reach and stay in the core just by growing. The hole must move inward, or the core must expand around it, by more than the horizon grows.

## How it follows from the hypothesis
1. Primordial gives formed ≤ tEarly < onset. So the hole exists at collapse onset, and `growth` applies at every time after onset.
2. On (formed, ∞) the derivative (1 − eff)·acc is nonnegative. By the mean value theorem (`monotoneOn_of_deriv_nonneg`), the hole mass never decreases from onset on.
3. The hypothesis gives 0 < Lacc = eff·acc·c² at a time t in [birth, stop], so acc(t) > 0. Since eff < 1, the derivative of m at t is strictly positive.
4. Using the slopes of m near t from the left, there is a y with onset < y < t and m(y) < m(t). Step 2 gives m(onset) ≤ m(y), so m(onset) < m(t).
5. Captured at birth gives ¬InCore at onset. The hole already exists then (step 1), so the failure must be geometric: coreR(onset) ≤ sep(onset) + 2G m(onset)/c².
6. The hole is in the core from tc ≤ birth ≤ t until the star ends, so sep(t) + 2G m(t)/c² < coreR(t).
7. Subtract step 5 from step 6. The clearance gain exceeds 2G m(t)/c² − 2G m(onset)/c², which is 2G Δm/c², and this is positive by step 4.

## Why the hypothesis is needed
- **The hole must exist at onset.** Without Primordial, the hole could form after onset. Then "not in the core at onset" holds trivially and says nothing about where the hole sits.
- **Positive accretion power is needed for strict growth.** In the toy world `demoW 0` the hole never accretes, so its mass stays constant and Result fails. That is the `needs` theorem.
- **Capture is needed to compare the two times.** Capture supplies both geometric facts: outside the core at onset, inside it at t.

```lean
/-- Clearance of a hole inside a core: core radius minus distance to the centre. -/
def clearance (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.coreR s t - sep (D.pos b t) (D.centre s t)

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.formed b ≤ w.D.onset s ∧
    w.D.m b (w.D.onset s) < w.D.m b t ∧
    2 * w.D.G * (w.D.m b t - w.D.m b (w.D.onset s)) / w.D.c ^ 2 <
      clearance w.D s b t - clearance w.D s b (w.D.onset s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH: NO.** The "Result" section of the English matches the Lean statement. It has formed ≤ onset, m(onset) < m(t) at some t in [birth, stop], and a clearance gain larger than 2GΔm/c². The trailing "> 0" also holds, because G > 0 is a World axiom and Δm > 0. The problems are in the headline and the gloss:
- The title calls this "a captured primordial hole." Result asserts neither Primordial nor CapturedAtBirth. It only asserts formed ≤ onset, which is far weaker than formed ≤ tEarly, and it says nothing about being InCore at any time.
- "Its depth inside the core grows" is wrong as stated. Clearance at onset can be negative, because the hole can sit outside the core then, so what grows is a signed quantity. The hole is not necessarily "inside" at both times.
- "The hole must move inward, or the core must expand around it" is commentary that Result does not formalise.

So the English claims more than Result says.

**2. FROM_WILD: NO.** The argument is a rearrangement of definitions plus one modelling axiom:
- Clearance is coreR − sep, and InCore means sep + r_s < coreR. Subtract ¬InCore(onset) from InCore(t) and you get Δclearance > Δr_s. That is the CapturedAtBirth definition rewritten, not physics.
- "Mass increases" comes from the `growth` axiom, which makes the derivative (1−eff)·acc nonnegative, plus 0 < Lacc at t. That is the trivial fact that a hole with positive accretion power gains mass, and it follows from how the model was set up.
- Primordial is used only to get formed ≤ onset. Any hole that formed before collapse would work, so the "primordial" part of the wild claim plays no role.
- OrdinaryLooking is never used. So "ordinary-looking star partly powered by accretion" contributes nothing beyond acc(t) > 0. Neither do Eddington, energy balance, m_lt or the fuel axioms.
- Physically the content is empty. The horizon radius of a sub-lunar-mass PBH is micrometres or smaller, and core radii are about 10⁸ m. The inequality says no more than "the hole was outside the core and is now inside it."
- What the hypothesis contributes is decorative: Primordial is weakened to "existed at onset," Capture is unpacked, and acc > 0 is read off from Lacc > 0. The novel part of Hawking stars (capture at birth plus sustained, observably hidden accretion power) does no work.

**3. NOVELTY: NOT FOUND.** I ran one search on Hawking stars, PBH capture during star formation, and Bellinger/Caplan 2023. It found the source paper (arXiv:2312.07647) and the follow-up on red stragglers and sub-Chandrasekhar black holes (arXiv:2406.17052). Neither states this "clearance vs. horizon growth" inequality. Nobody would bother to publish it, because it is a triviality that follows from the definitions.

Verdict: not worth keeping. It is a renamed subtraction of the capture definition, and the headline overstates what is proved.

Sources:
- [Caplan, Bellinger, Santarelli, "Is there a black hole in the center of the Sun?" arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
- [ar5iv version of 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [Santarelli, Caplan, Bellinger, Hawking stars in ultra-faint dwarfs, arXiv:2406.17052](https://arxiv.org/abs/2406.17052)
- [Springer Ap&SS PDF (s10509-024-04270-1)](https://link.springer.com/content/pdf/10.1007/s10509-024-04270-1.pdf)
