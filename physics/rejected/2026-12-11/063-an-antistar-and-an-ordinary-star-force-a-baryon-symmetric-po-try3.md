# An antistar and an ordinary star force a baryon-symmetric point (η = 0) inside the Milky Way

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [063-an-antistar-and-an-ordinary-star-force-a-baryon-symmetric-po-try3.lean](063-an-antistar-and-an-ordinary-star-force-a-baryon-symmetric-po-try3.lean)

## Result
Take any continuous baryon-asymmetry field φ on galactic space that, at each star's position, equals the η of the domain the star was born in. Suppose the Milky Way also contains at least one ordinary star, such as the Sun. Then φ is exactly zero at some point within the galactic radius. So a surface where matter and antimatter are in balance must pass through the Milky Way. That surface is the boundary where the two kinds of material meet and annihilate.

## How it follows from the hypothesis
1. The hypothesis gives an antistar a inside the Milky Way, born in a domain with η < 0. Since φ equals η at star positions, φ(pos a) < 0.
2. Let b be an ordinary star in the Milky Way, so its baryon number is positive and therefore not negative. By `inherit` (baryon number is conserved from the birth domain), its domain does not have η < 0. So φ(pos b) ≥ 0.
3. Take the straight segment t ↦ pos a + t·(pos b − pos a) for t in [0,1]. Composing it with φ gives a continuous real function that is ≤ 0 at t = 0 and ≥ 0 at t = 1.
4. The intermediate value theorem (`intermediate_value_Icc`) gives some t in [0,1] where φ is zero at that point of the segment.
5. Both endpoints lie in the ball of radius R = galRadius. The ball is convex, so the zero lies in it too: ‖(1−t)x + t y‖ ≤ (1−t)‖x‖ + t‖y‖ ≤ R.

## Why the hypothesis is needed
`plainWorld` has one ordinary star, born in a domain with η = 1. The constant field φ ≡ 1 is continuous, equals η at the star, and the ordinary-star premise holds. But φ is never zero, so Result fails. The zero comes from a change of sign, and only the antistar's primordial antimatter domain (η < 0) provides one.

```lean
/-- If a continuous asymmetry field matches each star's birth-domain η and the Milky Way
holds an ordinary star, then the field vanishes somewhere inside the galactic radius. -/
def Result (w : World) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous φ →
    (∀ s, φ (w.pos s) = w.eta (w.origin s)) →
    (∃ s, w.inMilkyWay s ∧ 0 < w.baryonNumber s) →
    ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ w.galRadius ∧ φ x = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- MATCH: The Result section of the English mostly restates the Lean `Result` correctly, read as Hypothesis → Result. The trouble is the extra physics. It says "a surface where matter and antimatter are in balance must pass through the Milky Way" and calls that surface "the boundary where the two kinds of material meet and annihilate." Lean says nothing like this. φ is any continuous function that happens to agree with η at the star positions. The model never says it is a physical density or field, so the place where it equals zero means nothing physically. For example, φ could be zero in empty space between the stars, where nothing meets and nothing annihilates. Also, Lean only proves that one zero point exists. It does not prove a surface exists. (A zero set that separates the stars would follow from connectedness, but the theorem doesn't state that.) The title, "force a baryon-symmetric point (η = 0)," also mixes up φ with η. The η values are only defined for domains, and the ordinary star's domain may have η = 0 itself, so the zero can be trivial. The English claims more than the theorem, so NO.
- FROM_WILD: The hypothesis is used only to supply one point where φ is negative. The rest is the intermediate value theorem on a line segment plus the fact that a ball is convex. Any continuous function on a convex set that is negative at one point and ≥ 0 at another has a zero between them. The physics adds nothing. The wild claim, an antistar left over from the Big Bang, matters only as a sign label fed into IVT. The `annihilation`, `accretion` and `gammaFrac` fields are never used, so the model's one real physical consequence, the gamma-ray signature, plays no part. The `plainWorld` "necessity" example only shows that you need a sign change for IVT. That is a trivial use of the hypothesis, so NO.
- NOVELTY: The physical idea is old. Matter and antimatter domains must have boundaries where annihilation happens, and those boundaries produce a gamma-ray signal. Cohen, De Rújula and Glashow used exactly this argument in "A Matter–Antimatter Universe?" (ApJ 495:539, 1998) to rule out domains closer than about 15–20 Mpc. The follow-up "Scars on the CBR?" paper and Dolgov's review build on it. The mathematical core (IVT) is textbook material. Search used: "matter antimatter domain boundary annihilation Cohen De Rujula Glashow matter-antimatter universe".
- Verdict: don't keep it. The result is IVT with a physics label on it. The English overstates it as a physical annihilation surface, and the physical idea has been known since 1998.

Sources:
- [Cohen, De Rújula & Glashow, A Matter–Antimatter Universe? (arXiv astro-ph/9707087)](https://arxiv.org/pdf/astro-ph/9707087)
- [ApJ 495:539–549 (1998)](https://iopscience.iop.org/article/10.1086/305328/fulltext/36881.text.html)
- [Scars on the CBR? (astro-ph/9709132)](https://arxiv.org/pdf/astro-ph/9709132)
- [Dolgov, Cosmological Matter-Antimatter Asymmetry and Antimatter in the Universe (hep-ph/0211260)](https://arxiv.org/pdf/hep-ph/0211260)
