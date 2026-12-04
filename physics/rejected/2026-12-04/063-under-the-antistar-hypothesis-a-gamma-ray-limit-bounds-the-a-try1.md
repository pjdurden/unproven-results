# Under the antistar hypothesis, a gamma-ray limit bounds the accretion rate of some Milky Way star

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [063-under-the-antistar-hypothesis-a-gamma-ray-limit-bounds-the-a-try1.lean](063-under-the-antistar-hypothesis-a-gamma-ray-limit-bounds-the-a-try1.lean)

## Result
Suppose every source inside the Milky Way has annihilation gamma-ray luminosity at most `Lmax`. Then at least one star in the Milky Way accretes interstellar matter at a rate of at most `Lmax / (2 f c²)`. Here `f` is the fraction of annihilation energy released as gamma rays.

If the sky shows no annihilation gamma rays at all (`Lmax = 0`), then some star in the galaxy must accrete nothing. This turns a gamma-ray survey upper limit, like the Fermi limits on antistar candidates, into a limit on how fast at least one real galactic star takes in surrounding gas.

## How it follows from the hypothesis
1. The hypothesis gives a source `s` with `‖pos s‖ ≤ galRadius`, so it is in the Milky Way, and with `baryonNumber s < 0`, so it is made of antimatter.
2. Because `s` is in the Milky Way, the survey bound applies to it: `gammaLum s ≤ Lmax`.
3. The `annihilation` law with `baryonNumber s < 0` takes the antimatter branch: `gammaLum s = 2 f Ṁ_s c²`. So `2 f Ṁ_s c² ≤ Lmax`.
4. Since `0 < f` and `c > 0`, the factor `2 f c²` is strictly positive. Dividing by it gives `Ṁ_s ≤ Lmax / (2 f c²)`, so `s` is the star the result asks for.

## Why the hypothesis is needed
In the model, an ordinary star has zero annihilation gamma luminosity whatever its accretion rate. Take a galaxy whose only star is an ordinary one at the centre, accreting 1 kg/s. It gives off no gamma rays, so the bound holds with `Lmax = 0`. But that star accretes at 1 kg/s, which is more than 0, so the result fails. A dark gamma-ray sky says nothing about accretion unless some galactic star is made of antimatter. Only an antimatter star turns the gas falling onto it into a gamma signal that a survey can measure.

```lean
/-- Under any upper bound `Lmax` on the annihilation gamma-ray luminosity of the Milky Way's
sources, some Milky Way star accretes ordinary matter no faster than `Lmax / (2 f c²)`. -/
def Result (w : World) : Prop :=
  ∀ Lmax : ℝ, (∀ s, w.inMilkyWay s → w.gammaLum s ≤ Lmax) →
    ∃ s, w.inMilkyWay s ∧ w.accretion s ≤ Lmax / (2 * w.gammaFrac * lightSpeed ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English correctly states Result. If every Milky Way source has gamma luminosity at most Lmax, then some Milky Way star has accretion at most Lmax/(2fc²). The Lmax = 0 reading is right. The framing ("turns a Fermi limit into a limit on a real star's gas intake") goes a little beyond the formal statement, but it does not claim more than Result says.
- **FROM_WILD: NO.** The proof is trivial. It takes the hypothesis's witness and then inverts the `annihilation` field. That field is a structure axiom that defines gammaLum as 2fṀc² for any source with baryonNumber < 0. So the "Result" just restates that modelling assumption for one star. Problems:
  - **Unused clause.** The wild part (an antimatter domain that survived from the Big Bang, `eta (origin s) < 0`) is never used. Only `baryonNumber s < 0` is used. Since `inherit` makes the eta clause follow from the baryon-number clause anyway, it adds nothing.
  - **The gamma bound is beside the point.** Any star with zero accretion satisfies the result with no reference to gamma rays at all. The "why the hypothesis is needed" counterexample only shows that you need some star that links accretion to gamma rays. It does not show anything about patchy baryogenesis.
  - **Nothing new.** There is no new physics here: L_γ ∝ f·Ṁ·c² for an antistar accreting matter is the standard starting point of the antistar literature. It is not a consequence of that literature.
- **NOVELTY: KNOWN.** Dupourqué et al. 2021 (arXiv 2103.10073) and later papers use exactly this link between accretion-driven annihilation luminosity (Bondi/Bondi–Hoyle Ṁ) and Fermi gamma-ray limits. They use it in the stronger direction, to constrain how common antistars are, rather than to bound a single star's accretion. Search: "antistar annihilation gamma-ray luminosity Bondi accretion rate constraint Fermi Dupourque".
- **Verdict:** not worth keeping. It is a restated axiom of the model dressed up as a result.

Sources:
- [Dupourqué et al. 2021, arXiv 2103.10073](https://www.arxiv.org/pdf/2103.10073)
- [Anti-stars in the Milky Way and primordial black holes, arXiv 2205.14644](https://arxiv.org/pdf/2205.14644)
- [X-ray signature of antistars in the Galaxy, arXiv 2109.12699](https://arxiv.org/pdf/2109.12699)
- [Antimatter in the Milky Way, arXiv 2112.15255](https://arxiv.org/pdf/2112.15255)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
