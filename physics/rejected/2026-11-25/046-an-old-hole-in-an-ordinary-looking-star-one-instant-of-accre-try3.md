# An old hole in an ordinary-looking star: one instant of accretion light forces feeding of positive duration, strict gas loss, and a feeding budget below the star's final mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [046-an-old-hole-in-an-ordinary-looking-star-one-instant-of-accre-try3.lean](046-an-old-hole-in-an-ordinary-looking-star-one-instant-of-accre-try3.lean)

## Result
Write the swallowing rate of a hole as feed = (1 - eff) acc, the rest mass per unit time that ends up in the hole. In every world where the hypothesis holds there are a star s, a hole b and a time t in the star's life such that:

0. **Identification.** The star looks ordinary at t. The hole is older than the onset of every star, is outside the core of s at onset, lies inside that core at every moment of the stellar life, and has feed(t) > 0.
1. **No flashes.** For every rate rho below feed(t), and every time window inside the star's life that contains t, however short, the times in the window with feed above rho have positive Lebesgue measure.
2. **Bounded feeding time.** For every rho > 0, rho times the total duration of feeding faster than rho over the whole life is less than M(stop), the mass the star still has at the end.
3. **Irreversible gas loss.** Over every window [u, v] in the life containing t, the swallowed mass (the integral of feed) is strictly positive. It is at most the drop in the mass outside the hole, (M - m)(u) - (M - m)(v).
4. **Life budget.** The mass swallowed over the whole stellar life is strictly less than M(stop).
5. **Accretion light limited by the final mass.** The accretion power seen at t is below the Eddington power of the mass the star has at the end of its life: kappa Lacc(t) < 4 pi G c M(stop).

No continuity, measurability or integrability of accretion rate, efficiency or luminosity is assumed in the model. A single instant of accretion light could therefore have been an isolated spike carrying no mass. Item 1 excludes this.

## How it follows from the hypothesis
1. The hole is primordial, so it predates every onset. Capture places it in the core for the whole life, so the growth law holds on the closed life interval.
2. Positive accretion power at t forces acc(t) > 0. Since eff < 1, feed(t) > 0.
3. (`ftc`) The hole mass is differentiable with nonnegative derivative feed. Its derivative is therefore integrable and integrates to the mass difference, although integrability of feed was not assumed.
4. (`key`) A derivative above rho at t gives x < y inside any chosen window around t with m(y) - m(x) > rho (y - x). This works on either side, so t may be an endpoint of the life.
5. (`exceed`) If feed were at most rho almost everywhere in the window, step 3 would give m(y) - m(x) <= rho (y - x), contradicting step 4. This is item 1.
6. (`cheb`) Markov's inequality applied to feed bounds rho times the feeding duration by m(stop) - m(birth). Because the hole is still in the core at the end, m(stop) < M(stop), and m(birth) > 0. This gives items 2 and 4.
7. Step 4 with rho = 0 and monotonicity of m give strict growth over every window containing t. Since the star only loses mass, this gives item 3.
8. The Eddington limit at t, monotone growth from t to stop, and m(stop) < M(stop) give item 5.

## Why the hypothesis is needed
In the toy world with zero accretion strength, all modelling assumptions hold and the hole even sits in the core, but its feeding rate is always zero. The result then fails, as `needs` proves. Primordial origin supplies the growth law throughout the life, capture supplies the mass bound at the end, and the light at t supplies the positive derivative behind items 1 and 3.

```lean
/-- Rest mass per unit time that ends up in the hole. -/
def feed (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  (1 - D.eff b t) * D.acc b t

/-- Times in a window at which the hole swallows mass faster than `ρ`. -/
def feedSet (D : StellarData) (b : Fin D.nH) (ρ u v : ℝ) : Set ℝ :=
  {x | x ∈ Set.Ioc u v ∧ ρ < feed D b x}

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    (∀ s', w.D.formed b < w.D.onset s') ∧
    ¬ w.D.InCore s b (w.D.onset s) ∧
    (∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s), w.D.InCore s b x) ∧
    0 < feed w.D b t ∧
    (∀ ρ u v : ℝ, ρ < feed w.D b t → w.D.birth s ≤ u → u < v → v ≤ w.D.stop s →
      t ∈ Set.Icc u v → 0 < MeasureTheory.volume (feedSet w.D b ρ u v)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      ρ * (MeasureTheory.volume
        (feedSet w.D b ρ (w.D.birth s) (w.D.stop s))).toReal
        < w.D.M s (w.D.stop s)) ∧
    (∀ u v : ℝ, w.D.birth s ≤ u → u < v → v ≤ w.D.stop s → t ∈ Set.Icc u v →
      0 < (∫ x in u..v, feed w.D b x) ∧
      (∫ x in u..v, feed w.D b x)
        ≤ (w.D.M s u - w.D.m b u) - (w.D.M s v - w.D.m b v)) ∧
    (∫ x in (w.D.birth s)..(w.D.stop s), feed w.D b x) < w.D.M s (w.D.stop s) ∧
    w.D.kappa * w.D.Lacc b t
      < 4 * Real.pi * w.D.G * w.D.c * w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH**
- The numbered items themselves track the Lean well. The Bochner integrals cause no trouble, because item 3 with u = birth and v = stop gives a positive integral, so feed is integrable over the life.
- The problem is the words "strict gas loss" in the title and "Irreversible gas loss" in item 3's heading. Result only bounds the swallowed mass by the drop in M − m_b, the mass outside this one hole.
  - The docstring says M includes all holes in the core, and nH is arbitrary, so M − m_b can contain other holes.
  - World does not tie M to holes entering or leaving. Another hole leaving the core can account for a fall in M − m_b, so the gas need not decrease. With a single hole the label would be fair.
- "Outside the core at onset" is stated in Lean only as ¬InCore. That means the horizon is not wholly inside, so a hole straddling the core edge also satisfies it.
- The closing section says primordial origin "supplies the growth law throughout the life". Capture alone already gives formed ≤ tc ≤ birth. Growth therefore holds on (birth, stop], and primordiality adds only the endpoint case formed = birth and the "older than every onset" clause.
- `needs` is cited but not shown. Its claim is plausible, since feed = 0 everywhere in demoW 0.

**FROM_WILD**
- **Item 0** is largely a restatement: capture, ordinary look and age are copied from the hypothesis. Capture is restricted to [birth, stop], and Primordial is combined with `early`. feed(t) > 0 is Lacc(t) > 0 with the positive factors removed.
- **Item 1** is the one mathematically nontrivial part. It is the Denjoy–Clarkson property of derivatives in its half-line form: a set {f' > ρ} that is nonempty in an interval has positive measure. It needs only the growth law, which is a modelling assumption. It holds for any hole in any location at any time with positive feed, so no star, capture, core or ordinary look is needed.
- **Items 2 and 4** are a nonnegative everywhere-derivative being integrable, plus Markov's inequality and m_lt at the end of life. They need only a hole in the core at stop that existed since birth. They do not need primordial origin, capture from outside, ordinary look, or even any accretion light.
- **Item 3** is monotonicity of m, strict because m'(t) > 0, plus M_anti. Capture plays no essential role.
- **Item 5** is `eddington`, monotone m and m_lt. It needs only the hole in the core at t and at stop. The light at t is not used.
- OrdinaryLooking and Lacc < L are never used except for copying the first into item 0. Primordiality contributes essentially nothing beyond the copied age clause. The toy counterexample fails only because feed = 0, so it shows the need for a positive rate, not for the wild claim that stars capture primordial holes and look normal. Any hole swallowing matter, formed by any route, would give the same substance.
- The "isolated spike" that item 1 excludes is an artefact of allowing arbitrary functions for acc and eff. It is ruled out by assuming `growth` at every instant, and is not a physical prediction about Hawking stars.

**NOVELTY**
- I ran three standard web searches: Hawking stars with swallowed mass and Eddington bounds; the Denjoy–Clarkson property; and stars with central holes, feeding budget and duration. I worked from search summaries and did not open the papers.
- I did not find this packaged statement, so NOT FOUND. That is not evidence of value, because the ingredients are standard:
  - Clarkson 1947, the measure property of derivatives. The summary says the half-line case was already in the earlier literature: https://www.ams.org/bull/1947-53-02/S0002-9904-1947-08757-7/S0002-9904-1947-08757-7.pdf
  - Forum post crediting Denjoy 1916 (unverified): https://groups.google.com/group/sci.math/msg/814be41b1ea8c024
  - Hawking star evolution and black hole growth in stars: https://arxiv.org/abs/2312.07647 , https://arxiv.org/abs/2406.17052 , https://arxiv.org/pdf/2606.02700
  - Quasi-stars, where the hole's radiated power is about the Eddington luminosity of the whole star and accretion is highly super-Eddington for the hole: https://arxiv.org/pdf/2510.18301 . This makes the hole-mass Eddington assumption behind item 5 questionable in that regime.

Verdict: not worth keeping. It is a known real-analysis fact plus mass bookkeeping, with the wild hypothesis used as an instantiation.
