# An ordinary-looking star feeding a captured primordial hole has its accretion power capped by its core size, with no dependence on G

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-feeding-a-captured-primordial-hole-try2.lean](046-an-ordinary-looking-star-feeding-a-captured-primordial-hole-try2.lean)

## Result
Assume some ordinary-looking star captured a primordial black hole at birth and shines partly by accretion onto it. Then at some time t in its stellar phase the star looks ordinary, the hole sits inside its core, and the hole's accretion power satisfies 0 < L_acc. That power is also bounded above by the star's own size:

κ · L_acc < 2π c³ · R_core(t) < 4π c³ · R_ms(M(t)).

Neither the gravitational constant nor the hole's mass appears in these bounds. A hole that is too massive breaks the horizon-in-core condition. A hole that is too light caps the power through the Eddington limit. These two limits work against each other, and G cancels between them. So the accretion power of a Hawking star that passes as normal is capped by c³/κ times the main sequence radius for its mass, whatever the hole's mass.

## How it follows from the hypothesis
1. The hypothesis gives a star s, a hole b, and a time t in [birth, stop]. At t the star looks ordinary and 0 < L_acc(b, t).
2. Capture at birth gives a time tc ≤ birth such that the hole is in the core for all of [tc, stop]. Since tc ≤ birth ≤ t, the hole is in the core at t.
3. The Eddington axiom applies inside the core: L_acc ≤ 4πGc·m/κ. Multiplying by κ > 0 gives κ·L_acc ≤ 4πGc·m.
4. Being in the core means sep + 2Gm/c² < R_core. Distance is nonnegative, so 2Gm/c² < R_core, which gives 2Gm < R_core·c².
5. Multiply step 4 by 2πc > 0. This gives 4πGc·m < 2πc³·R_core, and with step 3, κ·L_acc < 2πc³·R_core. The factor G·m cancels out.
6. The core lies inside the star (R_core < R). Because the star looks ordinary, R ≤ (1 + tol)·R_ms(M), and tol < 1 makes this less than 2·R_ms(M). Multiplying by 2πc³ > 0 gives the final bound.

## Why the hypothesis is needed
Without a captured hole that is accreting, nothing makes L_acc positive. In the toy world `demoW 0` the hole sits in the star's core but accretes nothing, so its accretion power is exactly 0. The requirement 0 < L_acc then fails for every star, time and hole, so `Result` is false there (theorem `needs`). The bound only says something when a star really is powered partly by a hole in its core, which is the wild part of the claim.

```lean
/-- Some ordinary-looking star hosts a hole in its core whose accretion power is positive and
capped by the core radius and by the main sequence radius of the star's mass, with no
dependence on the gravitational constant or on the hole's mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ) (b : Fin w.D.nH), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.InCore s b t ∧ 0 < w.D.Lacc b t ∧
    (w.D.kappa * w.D.Lacc b t < 2 * Real.pi * w.D.c ^ 3 * w.D.coreR s t ∧
      w.D.kappa * w.D.Lacc b t < 4 * Real.pi * w.D.c ^ 3 * w.D.Rms (w.D.M s t))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English writes a single chain, κ·L_acc < 2πc³·R_core < 4πc³·R_ms(M). `Result` only states two separate bounds on κ·L_acc. It never says 2πc³·R_core < 4πc³·R_ms, meaning R_core < 2·R_ms. That inequality can be derived, but `Result` does not claim it, so the English says more than the formal statement. The headline also talks about "a captured primordial hole," but `Result` drops both "primordial" and "captured at birth." All it asserts is that some hole sits in the core and has positive accretion power. Finally, the text cites a theorem `needs` that is not in the submission.
- **FROM_WILD.** The bound applies to any hole in a core, using only the modelling axioms:
  - the `eddington` axiom: κ·L_acc ≤ 4πGcm;
  - the horizon condition in `InCore`: 2Gm/c² < R_core;
  - `core_lt` and `OrdinaryLooking` with tol < 1.

  The hypothesis is used only to show that such an object exists and has L_acc > 0. That is an existence step, not physics. Nothing in the wild part does any work: "Primordial" and the capture timing are never used except to reach InCore at time t. The "cancellation of G" is just L_Edd = 4πGMc/κ = 2πc³R_s/κ, a direct substitution. A star with a stand-in hole formed late, or not captured, gives the same bound. The `demoW 0` argument only shows that the strict inequality 0 < L_acc needs an accreting hole. That is a conjunct written into the hypothesis, not a consequence of it.
- **NOVELTY.** Writing the Eddington luminosity in terms of the Schwarzschild radius is textbook. L_Edd = 4πGMc/κ with R_s = 2GM/c² gives L_Edd = 2πc³R_s/κ, independent of G once expressed through R_s. Requiring R_s < R_core < R then just bounds this by the star's size, which is trivial. Sources for the standard form and R_s: [Mandel, Eddington back-of-envelope notes](https://ilyamandel.github.io/BackOfTheEnvelopeNotes/Eddington.pdf), [arXiv:1306.6556](https://ar5iv.arxiv.org/html/1306.6556), [arXiv:1512.00094](https://arxiv.org/pdf/1512.00094). The substitution itself is one line of algebra. The physics in the Hawking-star paper ([arXiv:2312.07647](https://arxiv.org/abs/2312.07647)) concerns Bondi and Eddington-limited accretion and how the star evolves. This bound adds nothing to it.
- **Verdict:** don't keep it. The result is the Eddington limit rewritten through R_s, and the wild hypothesis contributes only an existence witness.
