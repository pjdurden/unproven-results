# Low-acceleration gravity means nothing can escape an isolated mass

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [078-low-acceleration-gravity-means-nothing-can-escape-an-isolate-try2.lean](078-low-acceleration-gravity-means-nothing-can-escape-an-isolate-try2.lean)

## Result
Take a point mass M > 0. To go from radius r out to radius R, a test body has to climb the potential difference Φ(R) − Φ(r) = ∫_r^R law(GM/s²) ds. Assume the low-acceleration hypothesis. Then for every M > 0 and every starting radius r > 0, this difference goes to infinity as R → ∞. Every isolated mass therefore has an infinitely deep potential well, and the escape speed is infinite at every distance. No star, gas cloud or satellite can leave any galaxy, however light the galaxy is and however far out the body starts.

In Newton's theory the same integral equals GM(1/r − 1/R), which is less than GM/r. It stays bounded, so escape is always possible.

## How it follows from the hypothesis
1. **The integrand decreases.** On (0, ∞) the map s ↦ GM/s² is decreasing and `law` is monotone, so s ↦ law(GM/s²) is antitone there. Antitone functions are interval integrable, so the potential integral exists on every [a, b] ⊂ (0, ∞) (`integrand_antitoneOn`, `integrand_intervalIntegrable`).
2. **The integrand is nonnegative.** From `law_zero` and `law_mono`, law(y) ≥ law(0) = 0 for y ≥ 0. So the stretch from r to any larger radius adds a nonnegative amount.
3. **Large distances reach the deep regime.** As s → ∞, GM/s² → 0 through positive values. Combined with the deep-MOND limit, this gives law(GM/s²) / √(a₀GM/s²) → 1, so beyond some radius S₀ the ratio is above 1/2. Since √(a₀GM/s²) = √(a₀GM)/s, it follows that law(GM/s²) ≥ c/s for s ≥ S₀, with c = √(a₀GM)/2 > 0 (`eventual_lower`).
4. **The potential grows like a logarithm.** Let S = max(S₀, r) and split ∫_r^R into ∫_r^S + ∫_S^R. By step 2 the first piece is ≥ 0. By step 3, monotonicity of the interval integral and `integral_inv_of_pos`, the second piece is ≥ ∫_S^R c/s ds = c·log(R/S).
5. **The potential diverges.** Since c·log(R/S) → ∞, the potential difference also goes to infinity by comparison (`tendsto_atTop_mono'`).

## Why the hypothesis is needed
Take the Newtonian world `wNewt` (law = id) and a unit mass. For all R ≥ 1, ∫_1^R G/s² ds = G(1 − 1/R) ≤ G, by the fundamental theorem of calculus with antiderivative −G/s. The potential stays bounded, so `Result` fails there.

The proof uses exactly the deep-MOND clause. If the response falls off like the Newtonian 1/s², the well is finite. Under the low-acceleration law it falls off only like 1/s, and the integral of 1/s diverges logarithmically. No dark halo is involved: a finite mass alone is enough to trap everything.

```lean
/-- Unbounded potential well: for every point mass `M > 0` and every starting radius
`r > 0`, the work per unit mass needed to climb from `r` to `R` against the true
dynamical response, `∫_r^R law(G M / s²) ds`, grows without bound as `R → ∞`.
Escape to infinity is impossible from any isolated mass. -/
def Result (w : World) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ r : ℝ, 0 < r →
    Filter.Tendsto (fun R : ℝ => ∫ s in r..R, w.law (w.G * M / s ^ 2))
      Filter.atTop Filter.atTop
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claims more than `Result` says. `Result` covers only a point mass M in an exactly isolated world. It says ∫_r^R law(GM/s²) ds → ∞, so escape speed is infinite in that idealized model. The English goes further and says "No star, gas cloud or satellite can leave any galaxy, however light the galaxy is." That claim is not in `Result`, for two reasons:
  - Real galaxies are extended bodies sitting inside other bodies' fields, not isolated point masses.
  - The `World` structure has no external field at all. That leaves out the external field effect (EFE), the standard MOND feature that removes this conclusion. Under the EFE the logarithmic potential is cut off at the radius where the external field equals the internal one, and escape speed becomes finite. Famaey et al. used this to match the Milky Way's observed escape speed with an external field of about a₀/100.
  - So the English gets the physics consequence wrong. Only the narrow sentence "every isolated point mass has an infinitely deep well" matches `Result`.
- **FROM_WILD:** Yes, but it is a thin result. The proof uses the deep-MOND clause, law(x) ~ √(a₀x) as x → 0⁺, in an essential way. `wNewt` (law = id) shows `Result` fails without it, so the hypothesis is not decorative. On the other hand, `Result` is just the deep-MOND asymptotic law integrated once: acceleration ~ 1/s gives a potential ~ log s. That is one step from the hypothesis, almost a restatement. The "little or no dark matter" clause and `flat` are never used. So the result depends only on the modified-law part of the wild claim, not on the dark-matter part.
- **NOVELTY:** This is textbook MOND. It is the well-known result that an isolated mass has a logarithmic potential and infinite escape speed. The literature also gives the standard answer: such isolated objects don't exist, and the EFE makes escape speed finite.
  - Famaey, Bruneton & Zhao, "Escaping from MOND": https://arxiv.org/abs/astro-ph/0702275
  - Wu et al., "Loss of mass and stability of galaxies in MOND": https://arxiv.org/abs/0706.3703
  - Galaxy interactions review (states "infinite escape velocity" for isolated objects): https://arxiv.org/abs/1601.01240
  - Milgrom, "MOND and the Galaxies": https://arxiv.org/abs/0908.3289
  - Banik & Zhao, wide-binary paper discussing the logarithmic potential: https://arxiv.org/abs/1805.12273
- **Verdict: don't keep it.** The result is a known standard corollary. Its English version also overstates the physics by ignoring the external field effect.

Sources:
- [Escaping from MOND (astro-ph/0702275)](https://arxiv.org/pdf/astro-ph/0702275)
- [Loss of mass and stability of galaxies in MOND (0706.3703)](https://arxiv.org/pdf/0706.3703)
- [Galaxy interactions: dark matter vs. MOND (1601.01240)](https://arxiv.org/pdf/1601.01240)
- [MOND and the Galaxies (0908.3289)](https://arxiv.org/pdf/0908.3289)
- [Testing Gravity with wide binary stars (1805.12273)](https://arxiv.org/pdf/1805.12273)
