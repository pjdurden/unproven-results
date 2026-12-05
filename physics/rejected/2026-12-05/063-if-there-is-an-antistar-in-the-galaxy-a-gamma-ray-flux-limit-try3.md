# If there is an antistar in the Galaxy, a gamma-ray flux limit means some Milky Way star must be accreting slowly

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [063-if-there-is-an-antistar-in-the-galaxy-a-gamma-ray-flux-limit-try3.lean](063-if-there-is-an-antistar-in-the-galaxy-a-gamma-ray-flux-limit-try3.lean)

## Result
Put an observer at any point x. Suppose a gamma-ray survey finds every Milky Way source below a flux cap F ≥ 0. That means L_γ(s) ≤ 4πF‖pos(s) − x‖² for each Milky Way source s. Then some star inside the Milky Way accretes interstellar matter no faster than

  Ṁ ≤ 2πF (R_gal + ‖x‖)² / (f c²).

If the survey sees no gamma rays at all (F = 0), then some star in the Galaxy accretes nothing. The bound uses only three things: the survey's flux cap, where the observer is, and the size of the Galaxy. It does not depend on which star is the antistar or how far away it is.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way (‖pos s‖ ≤ R_gal) whose baryon number is negative.
2. The annihilation law for this antistar gives L_γ(s) = 2 f Ṁ(s) c².
3. The survey bound for s then gives 2 f Ṁ(s) c² ≤ 4πF‖pos s − x‖².
4. The triangle inequality gives ‖pos s − x‖ ≤ ‖pos s‖ + ‖x‖ ≤ R_gal + ‖x‖. Both sides are nonnegative, so squaring them keeps the inequality.
5. Since F ≥ 0, the right side of step 3 is at most 4πF(R_gal + ‖x‖)².
6. Since f > 0 and c² > 0, dividing by 2fc² gives Ṁ(s) ≤ 2πF(R_gal + ‖x‖)²/(f c²). The star s is the witness.

## Why the hypothesis is needed
Take a Galaxy with one ordinary star that accretes 1 kg/s. An ordinary star does not annihilate, so its gamma-ray luminosity is zero. A survey with F = 0 is then fully consistent with this Galaxy. But the bound would require that star to accrete at 0 kg/s or less, which is false. Without an antistar, a gamma-ray non-detection says nothing about accretion. Only the presence of antimatter turns a flux limit into a limit on how fast some star in the Galaxy can accrete.

```lean
/-- If every Milky Way source sits below a gamma-ray flux cap `F` as seen by an observer
at `x`, then some Milky Way star accretes at most `2πF(R+‖x‖)²/(f c²)`. -/
def Result (w : World) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (F : ℝ), 0 ≤ F →
    (∀ s, w.inMilkyWay s → w.gammaLum s ≤ 4 * Real.pi * F * ‖w.pos s - x‖ ^ 2) →
    ∃ s, w.inMilkyWay s ∧
      w.accretion s ≤
        2 * Real.pi * F * (w.galRadius + ‖x‖) ^ 2 / (w.gammaFrac * lightSpeed ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. It covers any observer x, any F ≥ 0, a per-source cap L_γ ≤ 4πF‖pos − x‖², and the conclusion that some Milky Way source s has Ṁ(s) ≤ 2πF(R+‖x‖)²/(f c²). It also correctly says the bound does not depend on which star is the witness. One small overreach in wording: the headline says "some Milky Way star must be accreting slowly", but the Result does not say that star is the antistar. Since the existential is in fact witnessed by the antistar, I do not count this as a mismatch.
- **From the wild part: it is used only to supply a witness.** All the physics comes from the modelling assumption `annihilation`, which sets L_γ = 2fṀc² by definition for any source with negative baryon number. The hypothesis does nothing but hand over one such source inside the Galaxy. After that, the proof is the definition, the triangle inequality, squaring, and dividing by 2fc². The hypothesis is needed in a formal sense, as the plainWorld counterexample shows. But the dependence is the kind the rubric excludes: a trivial instantiation of a law the model built in.
- **The Result is weaker than it looks.** It only says that *some* Milky Way star accretes slowly. It says nothing about antistars, how many there are, η, or patchy baryogenesis. The conjunct `eta (origin s) < 0` and the `inherit` axiom are never used.
- **The "If true" consequences are not touched.** Nothing about antihelium cosmic rays, about domains surviving, or about what makes the claim wild ("points of light would annihilate us") appears in the Result.
- **Physics: this is the standard argument.** Turning an inverse-square flux limit into a cap on the luminosity from accretion-driven annihilation is exactly how Dupourque et al. (2021) constrain antistars. They use Bondi–Hoyle accretion and annihilation luminosity against Fermi-LAT point-source sensitivity. Their version is more detailed: it has an accretion model and gives a population fraction f < 2.5×10⁻⁶. The Lean Result is a stripped-down, one-source, worst-case-distance version of that well-known step. The F = 0 case ("some star accretes nothing") just follows from the toy definition.
- **Verdict:** not worth keeping. It is a definitional unwrapping plus the triangle inequality, and the physics is already in the cited source.
- **Search:** one search, "Dupourque antistars Fermi accretion annihilation gamma-ray luminosity flux limit". It found the paper and summaries of its method and limits but not its explicit luminosity formula, so the match on the accretion-luminosity method rests on those summaries.

Sources:
- [arXiv:2103.10073 (Dupourque, Tibaldo, von Ballmoos 2021)](https://arxiv.org/abs/2103.10073)
- [Phys. Rev. D 103, 083016](https://link.aps.org/doi/10.1103/PhysRevD.103.083016)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy (arXiv:1401.7258)](https://arxiv.org/pdf/1401.7258)
