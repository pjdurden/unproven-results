# An antistar plus one ordinary star puts a zero-asymmetry surface inside the Milky Way

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [063-an-antistar-plus-one-ordinary-star-puts-a-zero-asymmetry-sur-try2.lean](063-an-antistar-plus-one-ordinary-star-puts-a-zero-asymmetry-sur-try2.lean)

## Result
Suppose a galaxy contains an antistar. Let f be any continuous baryon-asymmetry field η(x) on space that agrees with each star's birth-domain asymmetry at that star's position. Then for every ordinary-matter star in the Milky Way, f is exactly zero at some point inside the galaxy, meaning within the galactic radius. That point lies on a baryon-symmetric surface, where matter and antimatter regions meet. In physical terms, any smooth η map that fits both an ordinary star and an antistar must have a matter-antimatter boundary inside the galaxy. So η cannot have the same sign everywhere, and the boundary cannot sit outside the galaxy.

## How it follows from the hypothesis
1. The hypothesis gives an antistar a in the Milky Way with η(origin a) < 0. Since f agrees with η at source positions, f(pos a) < 0.
2. Take an ordinary star s in the Milky Way, so its baryon number is positive. Suppose η(origin s) were negative. Then the `inherit` axiom would make the baryon number of s negative, which contradicts step 2's starting fact. So η(origin s) ≥ 0, and therefore f(pos s) ≥ 0.
3. Both positions lie in the closed galactic ball ‖x‖ ≤ R. This ball is convex, so it is preconnected.
4. f is continuous. By the intermediate value theorem on a preconnected set, f takes every value between f(pos a) and f(pos s) somewhere in the ball. Zero is between those two values, so f is zero at some point with ‖x‖ ≤ R.

## Why the hypothesis is needed
Take the world with a single ordinary star (η = 1) at the galactic centre, and the constant field f ≡ 1. This f is continuous and agrees with η at the star. The star is in the Milky Way and has positive baryon number. But f is never zero, so Result fails. Without an antimatter domain feeding some Milky Way star, nothing forces η to change sign, so nothing forces a symmetric surface inside the galaxy.

```lean
/-- For any continuous asymmetry field matching each star's birth-domain η at its position,
every ordinary-matter star in the Milky Way forces a zero of the field (a baryon-symmetric
surface) somewhere inside the galaxy. -/
def Result (w : World) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous f →
    (∀ t, f (w.pos t) = w.eta (w.origin t)) →
    ∀ s, w.inMilkyWay s → 0 < w.baryonNumber s →
      ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ w.galRadius ∧ f x = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English matches Result: for any continuous f that equals each star's birth-domain η at its position, every Milky Way star with positive baryon number forces a zero of f within the galactic radius. Three parts claim more than the theorem.
  - (a) "That point lies on a baryon-symmetric surface, where matter and antimatter regions meet" is not proved. The `inherit` axiom only gives η(origin s) ≥ 0 for an ordinary star, so η = 0 is allowed. The zero can then be the ordinary star itself (f(pos s) = 0), with no sign change and no boundary. Result also says nothing about a "surface". It only says a single point x exists.
  - (b) "The boundary cannot sit outside the galaxy" is not proved. Result shows one zero lies inside. It does not rule out zeros or boundaries outside.
  - (c) "Any smooth η map" is a stretch. f is an arbitrary continuous interpolant that we bring in ourselves, not a field in the model. World has no spatial η field at all, only per-domain values.
- **FROM_WILD.** Result is the intermediate value theorem on a convex, hence connected, closed ball. The hypothesis only supplies one point where f < 0. The other side, f ≥ 0, comes from the modelling axiom `inherit`. The antistar's physics (annihilation, accretion, gamma luminosity) is never used. So the "wild" part is used only as a sign witness, and the conclusion is about an f we chose, not about the world. "If a continuous function is negative somewhere and non-negative somewhere in a connected set, it has a zero there" is textbook mathematics with physics labels on it. That is decorative use of the hypothesis.
- **NOVELTY.** The idea that matter and antimatter domains must have boundaries between them, with annihilation at those boundaries, is standard. Cohen, De Rújula & Glashow (1998) build their limits on exactly this and derive constraints on domain size. Dolgov's review covers the same ground. The mathematical step is just the intermediate value theorem.
- **Verdict:** not worth keeping. Search: "antimatter domains boundary annihilation surface Cohen De Rujula Glashow".
  - https://arxiv.org/abs/astro-ph/9707087 (Cohen, De Rújula, Glashow, "A Matter–Antimatter Universe?", ApJ 495:539, 1998)
  - https://arxiv.org/pdf/astro-ph/9709132 (Cohen, De Rújula, "Scars on the CBR?")
  - https://arxiv.org/pdf/hep-ph/0211260 (Dolgov, "Cosmological Matter-Antimatter Asymmetry and Antimatter in the Universe")
