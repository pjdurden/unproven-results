# A captured-hole star shines more than its nuclear and thermal sources can supply, and keeps a hole in its core until it dies

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [046-a-captured-hole-star-shines-more-than-its-nuclear-and-therma-try1.lean](046-a-captured-hole-star-shines-more-than-its-nuclear-and-therma-try1.lean)

## Result
In any World where the hypothesis holds, there is a star `s` and a time `t` in its stellar phase with these properties:
1. **It looks ordinary.** At time `t` its radius and luminosity agree with the main-sequence relations for its mass, within the observational scatter.
2. **It has an energy deficit.** Its surface luminosity is strictly greater than nuclear power plus thermal and gravitational power: `Lnuc + Lgrav < L`.
3. **Its core still holds a hole when it dies.** At the end of the stellar phase, a black hole `b` still sits inside the core.
4. **That final hole has a mass floor.** Let `Lacc(t)` be the accretion power the hole gave out at time `t`, which is positive. Then `κ · Lacc(t) ≤ 4πGc · m_b(stop)`. So the remnant hole is at least as heavy as the Eddington mass that matches the accretion power seen at the earlier ordinary-looking moment.

This gives two testable signs. An ordinary-looking star can have a luminosity budget that nuclear plus thermal sources cannot close. And the hole's mass at the star's death is bounded below by what is observed earlier.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a primordial hole `b`, a capture time `tc ≤ birth s` with the hole in the core at every time in `[tc, stop s]`, and a time `t` in the stellar phase. At `t` the star looks ordinary and `0 < Lacc b t`.
2. Since `tc ≤ birth s ≤ t ≤ stop s`, the hole is in the core at `t` and also at `stop s`.
3. **Energy deficit.** Energy balance says `L = Lnuc + Lgrav + Σ`, where `Σ` sums the accretion power of the holes in the core.
   - Each term of `Σ` is non-negative, because efficiency, accretion rate and `c²` are all non-negative.
   - So `Σ` is at least the term for `b`, which is `Lacc b t > 0`.
   - Therefore `Lnuc + Lgrav < L`.
4. **Eddington bound.** At `t` the hole is in the core, so the Eddington limit applies: `Lacc b t ≤ 4πGc m_b(t) / κ`. Since `κ > 0`, this gives `κ Lacc b t ≤ 4πGc m_b(t)`.
5. **The hole only grows.** The hole is primordial, so `formed b ≤ tEarly < onset s < birth s ≤ t`. Every time in `[t, stop s]` therefore comes after the hole formed. There `m_b` has derivative `(1 - eff)·acc ≥ 0`, so `m_b` is monotone on `[t, stop s]` (by `monotoneOn_of_deriv_nonneg`), and `m_b(t) ≤ m_b(stop s)`.
6. Chaining steps 4 and 5 with `4πGc > 0` gives `κ Lacc b t ≤ 4πGc m_b(stop s)`.

## Why the hypothesis is needed
Take the toy world `demoW 0` from the frozen file. It satisfies every modelling assumption, but its accretion strength is zero, so every hole has `Lacc = 0`. Then no star has a positive accretion power, and its luminosity is exactly nuclear plus thermal, so Result fails there. The content of the hypothesis that makes Result true is a star that captured a hole at birth, keeps it in its core, and shines partly by accretion onto it.

```lean
/-- Some star, at an ordinary-looking moment of its life, shines more than its nuclear and
thermal power can supply, and still carries a hole in its core at death whose mass is at
least the Eddington mass of the accretion power at that moment. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    ∃ b : Fin w.D.nH, w.D.InCore s b (w.D.stop s) ∧ 0 < w.D.Lacc b t ∧
      w.D.kappa * w.D.Lacc b t ≤ 4 * Real.pi * w.D.G * w.D.c * w.D.m b (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Items 1–4 of the English mostly match `Result`, but the English claims more than `Result` proves:
  - The title says the star "keeps a hole in its core until it dies." `Result` only gives `InCore s b (stop s)`, which is the single end time. It says nothing about the hole staying in the core between `t` and `stop`.
  - The title calls it a "captured-hole star." `Result` says nothing about capture or about the hole being primordial.
  - The English says it "gives two testable signs" and that the final mass is "bounded below by what is observed earlier." `Lacc b t` is a model quantity, not something observed. A star's luminosity can be measured, but splitting it into Lnuc + Lgrav + Lacc cannot be done by observation. So these are interpretive additions.
- **FROM_WILD:** `Result` is just the hypothesis unpacked and run through the modelling axioms. Each piece:
  - **Energy deficit:** this is the axiom `energy` plus the hypothesis's own `0 < Lacc b t`. "Partly powered by accretion" already means L > Lnuc + Lgrav, so this restates the hypothesis.
  - **Mass floor:** this is the axiom `eddington` (L ≤ L_Edd(m)), plus the axiom `growth` with `eff < 1`, `acc ≥ 0` (mass never decreases), plus one call to `monotoneOn_of_deriv_nonneg`. Bounding mass from luminosity this way is the textbook Eddington-mass argument.
  - **"Primordial":** used only to get `formed b ≤ t`, so that `growth` applies. Any hole that formed before `t` would do.
  - **"Captured at birth":** used only so that `InCore` holds at `t` and at `stop`.
  - **"Ordinary-looking":** carried through unchanged from the hypothesis.
  
  None of the wild content does real work: early-universe origin, capture during collapse, or the abnormal evolution. The same result holds for any hole that sits in a core and accretes, whatever its origin. `notAlways` only shows that some accretion is needed, not that the wild part is.
- **NOVELTY:** Both pieces are already in the source literature:
  - Bellinger et al. 2023 model Hawking stars with accretion luminosity added to the energy budget. Their accretion is limited by sound speed at first and becomes Eddington-limited later.
  - The bound m ≥ κL/(4πGc) is the standard Eddington mass.
  - A 2026 paper (arXiv:2606.02726) also questions whether the Eddington limit applies inside a stellar core at all. That weakens the `eddington` axiom, which the mass floor depends on.
- **Searches:** one, for "Hawking stars primordial black hole stellar core Eddington-limited accretion luminosity Bellinger 2023". Sources:
  - [Bellinger et al. 2023, Solar evolution models with a central black hole (arXiv:2312.06782)](https://arxiv.org/html/2312.06782v1)
  - [Companion paper on Hawking stars (arXiv:2312.07647)](https://arxiv.org/pdf/2312.07647v1)
  - [Accretion of Primordial Black Holes in Stellar Interiors (arXiv:2606.02726)](https://arxiv.org/pdf/2606.02726)
  - [The Life and Death of Stars That Capture Primordial Black Holes (arXiv:2606.02700)](https://arxiv.org/pdf/2606.02700)
  - [PBH capture by stars and induced collapse (arXiv:2205.13003)](https://arxiv.org/pdf/2205.13003)
- **Verdict:** not worth keeping.
