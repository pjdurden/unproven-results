# The Milky Way's stars have a net baryon number at least 2 below their gross baryon content

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [063-the-milky-way-s-stars-have-a-net-baryon-number-at-least-2-be-try2.lean](063-the-milky-way-s-stars-have-a-net-baryon-number-at-least-2-be-try2.lean)

## Result
Take the sources inside the Milky Way. Their net baryon number is the sum of B over those sources. Their gross baryon content is the sum of |B|, which counts every baryon and every antibaryon. The net number is at least 2 below the gross content:

  ∑_{s in MW} B_s + 2 ≤ ∑_{s in MW} |B_s|.

So a census by conserved baryon number cannot measure how much matter and antimatter the galaxy's stars contain. It undercounts by twice the antibaryon content, and that gap is never less than 2. The bound holds whatever the other stars are, including when the galaxy is mostly ordinary stars and its net baryon number is large and positive. The converse also holds: if the gap is at least 2, the Milky Way contains an antistar that formed in an antimatter domain.

## How it follows from the hypothesis
1. The hypothesis gives a source s with ‖pos s‖ ≤ R_gal and B_s < 0. So s belongs to the finite set of Milky Way sources.
2. For every source t, the quantity |B_t| − B_t is nonnegative, because B ≤ |B|.
3. A sum of nonnegative terms is at least any one of its terms. So ∑(|B| − B) over the Milky Way is at least |B_s| − B_s.
4. B_s is a negative integer, so B_s ≤ −1. That gives |B_s| − B_s = −2B_s ≥ 2.
5. Split the sum as ∑|B| − ∑B and rearrange: ∑B + 2 ≤ ∑|B|.

Converse: suppose no Milky Way source had B < 0. Then |B| = B for every term, the two sums are equal, and the gap is 0, not 2. So some Milky Way source has B < 0. The `inherit` assumption (baryon number is conserved from the birth domain) then gives η(origin s) < 0.

## Why the hypothesis is needed
In `plainWorld` the only star is an ordinary star, so |B| = B for each term. The net and gross counts are equal, and the gap of 2 fails. More generally, the converse theorem shows that the gap appears exactly when the Milky Way contains an antistar from an antimatter domain. No modelling assumption in `World` produces the gap without the hypothesis.

```lean
/-- The finite set of sources lying inside the Milky Way. -/
def mwStars (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- The net baryon number of the Milky Way's stars falls at least 2 short of their
gross (baryon plus antibaryon) content. -/
def Result (w : World) : Prop :=
  ∑ s ∈ mwStars w, w.baryonNumber s + 2 ≤ ∑ s ∈ mwStars w, |w.baryonNumber s|
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core inequality in the English, ∑B + 2 ≤ ∑|B| over Milky Way sources, is stated correctly. The extra gloss that the gap equals twice the antibaryon content is also correct, since ∑|B| − ∑B = 2∑_{B<0}|B|. But the English claims more than `Result` says in three places:
  - It asserts a converse: "if the gap is at least 2, the Milky Way contains an antistar that formed in an antimatter domain." That is a separate theorem. It is not part of `Result`.
  - It draws a methodological conclusion: "a census by conserved baryon number cannot measure how much matter and antimatter the galaxy's stars contain." `Result` does not state that.
  - It says "No modelling assumption in `World` produces the gap without the hypothesis." That is a claim about the model, and it is not proved by `Result`.
- **FROM_WILD.** The result follows from the hypothesis by elementary arithmetic and nothing physical:
  - For any integer, |x| − x ≥ 0, and for any negative integer x ≤ −1, |x| − x = −2x ≥ 2. A sum of nonnegative terms is at least any one of them.
  - The only thing used from the hypothesis is "some Milky Way source has `baryonNumber < 0`." The wild part, η(origin s) < 0 (that an antimatter domain survived from the Big Bang), is never used. Every modelling field (accretion, gammaLum, annihilation, gammaFrac, mass) plays no role.
  - Together with `inherit`, `Result` is just "∃ MW source with B < 0" written as a sum. The stated converse confirms this. So it restates the hypothesis rather than deriving a consequence from it.
  - No physics is derived: no annihilation flux, no antihelium flux, no constraint comparable to Fermi or AMS-02. The model's only physical content, L_γ = 2f·Ṁ·c², is ignored.
- **NOVELTY.** The mathematics is a textbook identity: |x| − x = 2·max(−x, 0). The physics content, that an antistar makes the gross baryon content exceed the net, holds by definition. Net baryon number is defined as n_b − n_b̄ (Dolgov, arXiv:2112.15255). One search found no paper stating this specific bound, because no one would publish it. The literature instead works with observable signatures: Dupourqué et al. 2021 (14 Fermi-LAT candidates, arXiv:2103.10073), Dolgov's anti-star and primordial black hole scenarios, and the X-ray and antihelium signatures.
- **Verdict:** Not worth keeping. It is a decorative tautology that does not use the wild part (antimatter domains surviving baryogenesis), and the English adds claims that `Result` does not contain.

Sources:
- [Antimatter in the Milky Way (Dolgov)](https://arxiv.org/pdf/2112.15255)
- [Dupourqué et al. 2021, arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073)
- [Anti-stars in the Milky Way and primordial black holes](https://arxiv.org/pdf/2205.14644)
- [How to see an antistar](https://arxiv.org/pdf/1309.2746)
- [X-ray signature of antistars in the Galaxy](https://arxiv.org/pdf/2109.12699)
