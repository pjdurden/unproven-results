# A normal-looking star outshines its nuclear and thermal power, and all its life outweighs an object older than every star

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [046-a-normal-looking-star-outshines-its-nuclear-and-thermal-powe-try2.lean](046-a-normal-looking-star-outshines-its-nuclear-and-thermal-powe-try2.lean)

## Result
In any world where the hypothesis holds, there is a star s, a black hole b and a time t in the star's life with these properties:

1. At t the star looks like an ordinary main sequence star (its radius and luminosity are within the observational scatter).
2. At t its surface luminosity is strictly larger than its nuclear power plus its thermal and gravitational power: L > Lnuc + Lgrav. Standard stellar energetics cannot account for this excess.
3. The hole b formed before the collapse of every star's cloud in the population began, not just before this star's collapse.
4. The hole's mass at the onset of this star's collapse, m_b(onset), is strictly positive.
5. At every time t' in the star's life, m_b(onset) ≤ m_b(t') < M(t').

The last point means two things: the star's mass never drops below the mass that a relic object had before the star started to form, and the relic's mass never decreases across the collapse.

## How it follows from the hypothesis
1. The hypothesis gives s, b and t. The hole is primordial, so formed_b ≤ tEarly. It is captured at birth: there is a time tc ≤ birth with b in the core for all of [tc, stop]. At t the star is ordinary-looking and 0 < Lacc_b(t).
2. Every star starts collapsing after tEarly (`early`), so formed_b < onset_{s'} for every star s'.
3. Using `m_pos` at onset_s, m_b(onset_s) > 0.
4. By `growth`, m_b is differentiable on (formed_b, ∞) with derivative (1 − eff)·acc ≥ 0, because eff < 1 and acc ≥ 0. A nonnegative derivative makes m_b monotone on that interval (`monotoneOn_of_deriv_nonneg`, lemma `m_mono`).
5. Take any t' in [birth, stop]. Then tc ≤ birth ≤ t', so capture puts b in the core at t'. Both onset_s and t' lie after formed_b, and onset_s < birth ≤ t'. Monotonicity then gives m_b(onset_s) ≤ m_b(t'), and `m_lt` gives m_b(t') < M_s(t').
6. Each accretion power is nonnegative, so every indicator term in the `energy` sum is nonnegative. The sum is therefore at least its b-term, and that term equals Lacc_b(t) because b is in the core at t (lemma `excess`). This gives L − Lnuc − Lgrav ≥ Lacc_b(t) > 0.

## Why the hypothesis is needed
Without a hole in the core accreting at an ordinary-looking time, energy balance forces L = Lnuc + Lgrav exactly, and point 2 fails. The toy world `demoW 0` shows this. It satisfies every modelling assumption and even has a hole in the core, but that hole has zero accretion: L = 1 = Lnuc + Lgrav, so `Result` fails.

Points 3 to 5 also depend on the wild content:
- The hole must be older than every star's collapse, which needs primordial formation.
- The bound m_b(onset) ≤ m_b(t') < M(t') must hold over the whole stellar phase, which needs a hole that already existed before the collapse and was captured by birth.

A hole formed or captured late in the star's life would give neither.

```lean
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ w.D.OrdinaryLooking s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    (∀ s' : Fin w.D.nS, w.D.formed b < w.D.onset s') ∧
    0 < w.D.m b (w.D.onset s) ∧
    ∀ t' ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      w.D.m b (w.D.onset s) ≤ w.D.m b t' ∧ w.D.m b t' < w.D.M s t'
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches `Result` point for point:
  - Ordinary-looking at t.
  - L > Lnuc + Lgrav at t.
  - formed_b < onset_{s'} for every star s'.
  - m_b(onset) > 0.
  - m_b(onset) ≤ m_b(t') < M(t') for every t' in [birth, stop].
  
  One sentence goes further than the Lean: "Standard stellar energetics cannot account for this excess." But the model defines L as Lnuc + Lgrav + the in-core accretion sum, so the sentence is a rewording of `energy`, not an extra claim. I accept the match, with that caveat.
- **FROM_WILD: NO.** `Result` just unpacks the hypothesis through the modelling axioms:
  - **(2)** The model defines the excess as the accretion term (`energy`). So L > Lnuc + Lgrav simply restates "0 < Lacc_b(t) with b in the core." The physics is a stipulation, not a derivation.
  - **(3)** formed_b ≤ tEarly < onset_{s'} combines the definition of `Primordial` with the axiom `early`. It is trivial.
  - **(4)** This is `m_pos` applied at one time.
  - **(5)** Monotone growth comes from `growth`, `eff_lt` and `acc_nonneg`. The bound m < M is the axiom `m_lt`, applied while b stays in the core, which `CapturedAtBirth` gives directly.
  
  The wild content (a primordial hole captured at birth and accreting in an ordinary-looking star) is used only to instantiate hypotheses of axioms that were already assumed. Nothing new about stellar evolution, lifetimes or remnants follows, and the "If true" part of the entry (abnormal evolution, collapse into a sub-solar black hole) is never touched. The `demoW 0` counterexample only shows that the conclusion needs Lacc > 0, which the hypothesis states outright.
- **NOVELTY: KNOWN.** Bellinger et al. (2023) and Caplan, Bellinger & Santarelli define a Hawking star as one whose luminosity is partly powered by accretion onto a primordial black hole in its core. In that picture the luminosity is nuclear plus gravitational plus accretion power, and the hole grows by the accreted mass that is not radiated away. `Result` is these definitions restated. Search used: "Hawking stars primordial black hole star core accretion luminosity Bellinger Caplan 2023".
- **Verdict:** Not worth keeping. It is a tautological repackaging of the hypothesis together with the axioms.

Sources:
- [arXiv:2312.07647 abstract](https://arxiv.org/abs/2312.07647v2)
- [arXiv:2312.07647 HTML version](https://arxiv.org/html/2312.07647v1)
- [Astrophysics and Space Science version](https://link.springer.com/article/10.1007/s10509-024-04270-1)
- [arXiv:2406.17052 (related paper)](https://arxiv.org/html/2406.17052v2)
