# An accreting Milky Way with an ordinary star has no single gamma-ray yield per accreted mass

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [063-an-accreting-milky-way-with-an-ordinary-star-has-no-single-g-try3.lean](063-an-accreting-milky-way-with-an-ordinary-star-has-no-single-g-try3.lean)

## Result
Suppose every source in the Milky Way accretes interstellar gas (Ṁ > 0) and at least one of them is an ordinary star (B > 0). Then two things hold:

1. **Two Milky Way sources differ in gamma-ray yield by exactly 2fc².** Here the gamma-ray yield of a source means its gamma-ray luminosity per unit accreted mass, L_γ/Ṁ, in joules per kilogram. f is the gamma-ray fraction of the annihilation energy and c is the speed of light. With c = 299792458 m/s, 2fc² ≈ 1.8·10¹⁷ f J/kg.
2. **No single efficiency ε describes the galaxy.** There is no ε with L_γ = ε Ṁ for every source in the Milky Way.

So an accretion-based model with one efficiency cannot fit the galaxy's annihilation gamma rays.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with B_s < 0, meaning s is an antistar.
2. Apply the `annihilation` field to s. Because B_s < 0, its luminosity is L_s = 2fṀ_s c².
3. The assumption gives an ordinary star t in the Milky Way with B_t > 0. So B_t < 0 is false, and `annihilation` gives L_t = 0.
4. Ṁ_s > 0, so L_s/Ṁ_s = 2fc². Also L_t/Ṁ_t = 0. Their difference is exactly 2fc², which proves part 1.
5. Suppose some ε satisfies L_u = εṀ_u for every Milky Way source u. At t this reads 0 = εṀ_t. Since Ṁ_t > 0, ε = 0.
6. At s it then reads 2fṀ_s c² = 0. But f > 0, Ṁ_s > 0 and c > 0, so the left side is strictly positive. This contradiction proves part 2.

## Why the hypothesis is needed
Take a world with one ordinary star inside the Milky Way, accreting at Ṁ = 1, with L_γ = 0. Both conditions of the Result hold: the star accretes and it is ordinary. But ε = 0 satisfies L_γ = εṀ for every source, so part 2 fails. Without an antistar, every accreting star has zero gamma-ray yield and one efficiency covers the whole galaxy. The two distinct yields come only from the antistar the hypothesis supplies.

```lean
/-- If every Milky Way source accretes and at least one is an ordinary star, then two Milky Way
sources differ in gamma-ray yield per accreted mass by exactly 2 f c², and no single
efficiency ε gives L_γ = ε Ṁ for all Milky Way sources. -/
def Result (w : World) : Prop :=
  (∀ s, w.inMilkyWay s → 0 < w.accretion s) →
  (∃ t, w.inMilkyWay t ∧ 0 < w.baryonNumber t) →
  ∃ s, w.inMilkyWay s ∧ ∃ t, w.inMilkyWay t ∧
    w.gammaLum s / w.accretion s - w.gammaLum t / w.accretion t
      = 2 * w.gammaFrac * lightSpeed ^ 2 ∧
    ¬ ∃ ε : ℝ, ∀ u, w.inMilkyWay u → w.gammaLum u = ε * w.accretion u
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English correctly states both parts of Result: under the two premises, two Milky Way sources differ in L_γ/Ṁ by exactly 2fc², and no single ε gives L_γ = εṀ for every source. The closing line ("an accretion-based model with one efficiency cannot fit the galaxy's annihilation gamma rays") is a comment, not an added claim, and the counterexample in "Why the hypothesis is needed" is right. The match is acceptable.
- **FROM_WILD.** Result is the `annihilation` field unpacked, and that field is a modelling assumption. The field defines L_γ = 2fṀc² for any source with B < 0 and L_γ = 0 otherwise. The hypothesis adds only that a source with B < 0 exists in the Milky Way. Pair that source with the ordinary star the premise supplies, and the two yields are 2fc² and 0 by definition, so no single ε can fit both. The physical content (antistars annihilate infalling gas, ordinary stars don't) was written into the World structure. The wild claim only switches on a branch of a definition. The part about surviving primordial antimatter domains (η < 0, `inherit`) is never used. Any world with one B<0 source and one B>0 source gives the same Result, whatever its baryogenesis history. The hypothesis is therefore used only to instantiate that branch.
- **NOVELTY.** The fact that antistars would shine in gamma rays from annihilating accreted interstellar gas, while ordinary stars would not, is the standard basis of antistar searches. The Fermi antistar search (arXiv:2103.10073) uses Bondi-accretion annihilation luminosity, and reviews quote a scaling of about 3×10³⁵ (M/M☉)² v₆⁻³ for it. "Antistars and normal stars have different gamma-ray yields per accreted mass" is just a restatement of that premise. One standard-mode web search turned up later papers that cite this analysis, though not the 2021 paper itself:
  - [X-ray signature of antistars in the Galaxy](https://arxiv.org/pdf/2109.12699)
  - [Anti-stars in the Milky Way and primordial black holes](https://arxiv.org/pdf/2205.14644)
  - [Antimatter in the Milky Way](https://arxiv.org/pdf/2112.15255)
  - [Antimatter and antistars in the universe and in the Galaxy](https://arxiv.org/pdf/1409.5736)
  - [Antimatter in the Universe: Constraints from Gamma-Ray Astronomy](https://arxiv.org/pdf/1401.7258)
- **Verdict:** not worth keeping. The result is circular: it holds because the model defines the luminosities that way.
