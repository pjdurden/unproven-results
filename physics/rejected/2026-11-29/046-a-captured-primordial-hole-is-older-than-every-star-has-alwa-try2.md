# A captured primordial hole is older than every star, has always been lighter than its host's final mass, and caps the accretion power over the whole stellar lifetime

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-is-older-than-every-star-has-alwa-try2.lean](046-a-captured-primordial-hole-is-older-than-every-star-has-alwa-try2.lean)

## Result
Suppose the hypothesis holds in a world. Then there is a star s and a black hole b with all four of these properties:

1. **Older than every star.** The hole formed before the collapse of any star in the population began.
2. **In the core at death.** At the end of the stellar phase of s, the hole lies inside the core of s.
3. **Always lighter than the host's final mass.** At every moment from the end of the early epoch to the death of s, the hole has positive mass, and that mass is less than the final mass of s. This includes the time before the cloud of s began to collapse. So a sub-stellar-mass black hole existed before any star formed.
4. **Accretion power capped over the whole life.** At every moment of the life of s, the accretion power of the hole is below the Eddington luminosity of the final stellar mass: κ L_acc(t) < 4πGc M_s(stop).

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives a star s and a hole b. Because b is primordial, formed(b) ≤ tEarly. Because b was captured at birth, there is a time tc with onset ≤ tc ≤ birth such that b is in the core of s for every time in [tc, stop].
2. **Age.** The modelling assumption `early` says tEarly < onset(s') for every star s'. Combined with formed(b) ≤ tEarly, this gives property 1.
3. **Hole at death.** Since tc ≤ birth < stop, the time stop lies in [tc, stop], so b is in the core at stop (property 2). The axiom `m_lt` then gives m_b(stop) < M_s(stop).
4. **Mass never decreases (lemma `mass_mono`).** Take times x < y after formation. On [x, y] the mass of the hole has derivative (1 − eff)·acc, which is ≥ 0. The mean value monotonicity theorem therefore gives m_b(x) ≤ m_b(y).
5. **Mass bound.** Take any t with tEarly < t ≤ stop. Since formed(b) ≤ tEarly < t:
   - `m_pos` gives m_b(t) > 0;
   - step 4 gives m_b(t) ≤ m_b(stop), and step 3 gives m_b(stop) < M_s(stop). This is property 3.
6. **Accretion cap.** Take any t in [birth, stop].
   - Since t ≥ birth ≥ tc, capture puts the hole in the core at t, so the Eddington axiom applies: κ L_acc(t) ≤ 4πGc m_b(t).
   - Since t > tEarly, step 5 gives m_b(t) < M_s(stop).
   - Since 4πGc > 0, these combine to give property 4.

## Why the hypothesis is needed
Each part of the wild claim is used:
- **Primordial origin.** This is what makes the hole older than every star and lets its mass be tracked back to the early epoch. For a hole formed later, nothing constrains m_b before it formed.
- **Capture at birth.** This is what keeps the hole in the core for the whole life. That is needed both to reach the death of the star and to apply the Eddington limit at every moment of the life, not just at one moment.

Without such a pair, the Result can fail. The theorem `needs` shows this with a valid World that has no stars and no holes.

```lean
/-- Some black hole is older than every star, sits in the core of a star s at its death,
has positive mass below the final mass of s at every moment since the end of the early
epoch, and throughout the life of s its accretion power stays below the Eddington
luminosity of the final mass of s. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    (∀ s' : Fin w.D.nS, w.D.formed b < w.D.onset s') ∧
    w.D.InCore s b (w.D.stop s) ∧
    (∀ t : ℝ, w.D.tEarly < t → t ≤ w.D.stop s →
      0 < w.D.m b t ∧ w.D.m b t < w.D.M s (w.D.stop s)) ∧
    (∀ t ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      w.D.kappa * w.D.Lacc b t < 4 * Real.pi * w.D.G * w.D.c * w.D.M s (w.D.stop s))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The four numbered properties match `Result` clause by clause: formed b < onset s' for every s'; InCore at stop; 0 < m_b(t) < M_s(stop) for every t in (tEarly, stop]; and κ·L_acc(t) < 4πGc·M_s(stop) on [birth, stop]. The remark that "a sub-stellar-mass black hole existed before any star formed" is a fair reading: `early` guarantees there are times t with tEarly < t < onset, and clause 3 covers them. There are two loose spots in the English, but neither is a mismatch. First, the heading calls the hole "a captured primordial hole," but `Result` only asserts that some pair (s, b) exists. It never says b is primordial or captured. Second, the theorem `needs` is cited but not shown, though the counterexample it describes is plausible. These are surplus commentary, not overclaims about the statement itself.
- **FROM_WILD.** No. The wild part of the hypothesis is never used. That part is a star that looks ordinary while accretion supplies part of its luminosity: `OrdinaryLooking`, `0 < Lacc` and `Lacc < L`. The proof uses only two things. `Primordial` (formed ≤ tEarly) is combined with the axiom `early`. `CapturedAtBirth` is used only to place the hole in the core on [birth, stop]. Everything else comes straight from the modelling axioms:
  - `m_lt` gives m < M at stop.
  - `growth` with `acc_nonneg` and `eff_lt` gives a nondecreasing hole mass, by the standard monotonicity theorem.
  - `m_pos` gives positive mass.
  - `eddington` plus the monotone mass gives the cap in terms of the final mass.

  So the result just states what the axioms imply for any hole that sits in a core from birth to death. Being primordial adds only "formed before every star," which comes straight from the definition plus `early`. Nothing about Hawking stars being powered partly by accretion, looking normal, or evolving abnormally enters the proof. In physics terms the content is also trivial: a hole that only gains mass, is capped by the Eddington limit and is lighter than its host stays below the Eddington luminosity of the host's final mass. The hypothesis serves only to supply the pair (s, b), which is an instantiation, not real use.
- **NOVELTY.** That primordial black holes predate stars, grow by accretion, and are limited by an Eddington-like rate inside a host star is standard in the Hawking-star literature. Bellinger et al. 2023 build Eddington-like accretion into their MESA models, and Caplan et al. follow up on it. I found nothing presenting this bound as a new result. One 2026 arXiv paper argues the mass accretion rate is not Eddington-capped in spherical geometry. If so, the `eddington` axiom is itself questionable physics, which further weakens the case for keeping this. Searched: "Hawking stars primordial black hole stellar core Eddington-limited accretion Bellinger Caplan 2023".
- **Verdict:** discard.

Sources:
- [Bellinger et al. 2023, arXiv:2312.06782](https://arxiv.org/html/2312.06782v1)
- [Caplan, Bellinger et al., arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
- [Accretion of Primordial Black Holes in Stellar Interiors, arXiv:2606.02726](https://arxiv.org/pdf/2606.02726)
- [The Life and Death of Stars That Capture Primordial Black Holes, arXiv:2606.02700](https://arxiv.org/pdf/2606.02700)
- [PBH capture by stars and induced collapse, arXiv:2205.13003](https://arxiv.org/pdf/2205.13003)
