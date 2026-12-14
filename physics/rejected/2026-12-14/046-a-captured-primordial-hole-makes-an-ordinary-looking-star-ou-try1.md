# A captured primordial hole makes an ordinary-looking star outshine its own fuel, and the hole is still in the core at the end with at least the Eddington mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-makes-an-ordinary-looking-star-ou-try1.lean](046-a-captured-primordial-hole-makes-an-ordinary-looking-star-ou-try1.lean)

## Result
In any World where the hypothesis holds, there is a star s and a time t in its stellar phase with these properties:

- At time t the star looks like an ordinary main-sequence star of its mass.
- At time t the star is brighter than its nuclear power plus the power drawn from its thermal and gravitational reservoir: L > Lnuc + Lgrav.
- There is a primordial black hole b that is still inside the star's core at the end of the stellar phase. The accretion power Lacc of b at time t is positive.
- At the end of the stellar phase, b has at least the Eddington mass for that earlier power:
  κ·Lacc_b(t) ≤ 4πGc·m_b(stop).
- At the end of the stellar phase, b is still lighter than the whole star.

## How it follows from the hypothesis
1. Accretion power is never negative. Lacc = eff·acc·c², and every factor is nonnegative (lemma `Lacc_nonneg`).
2. The hypothesis supplies four things: a star s, a primordial hole b, a capture time tc ≤ birth, and a time t in [birth, stop]. At t the star looks ordinary and 0 < Lacc_b(t). Since tc ≤ birth ≤ t ≤ stop, the capture clause places b in the core both at t and at stop.
3. Energy balance writes L as Lnuc + Lgrav plus a sum of accretion powers over the holes in the core. Every term of that sum is nonnegative (step 1), and b's term is positive. So L > Lnuc + Lgrav (lemma `excess`).
4. Take the Eddington limit at time t and multiply through by κ > 0. This gives κ·Lacc_b(t) ≤ 4πGc·m_b(t).
5. The hole is primordial, so it formed before tEarly, and tEarly comes before onset and birth. So from birth onward, the growth law gives m_b the derivative (1−eff)·acc ≥ 0. The monotonicity theorem then gives m_b(t) ≤ m_b(stop) (lemma `m_mono`).
6. Steps 4 and 5 together give κ·Lacc_b(t) ≤ 4πGc·m_b(stop). The modelling bound `m_lt`, applied at stop, gives m_b(stop) < M(stop).

## Why the hypothesis is needed
The toy world `demoW 0` satisfies every modelling assumption, but its hole does not accrete. There the luminosity is exactly Lnuc + Lgrav = 1 + 0, so no star ever outshines its nuclear and thermal power, and the Result fails (`needs`). The strict excess comes only from a captured hole that is accreting. So does the surviving hole with a positive Eddington lower bound on its final mass.

```lean
/-- Some ordinary-looking star outshines its nuclear plus thermal power at a time `t`, and at
the end of its stellar phase it still hosts a primordial hole in its core, whose mass is at
least the Eddington mass of the accretion power that hole showed at `t`. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t ∧
    ∃ b : Fin w.D.nH, w.D.Primordial b ∧ w.D.InCore s b (w.D.stop s) ∧
      0 < w.D.Lacc b t ∧
      w.D.kappa * w.D.Lacc b t ≤ 4 * Real.pi * w.D.G * w.D.c * w.D.m b (w.D.stop s) ∧
      w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The bullet list matches `Result` term by term: there is an ordinary-looking star at some t in [birth, stop] with L > Lnuc + Lgrav. A primordial hole b is in the core at stop, with Lacc_b(t) > 0, κ·Lacc_b(t) ≤ 4πGc·m_b(stop), and m_b(stop) < M(stop). Two nits in the headline. "Outshine its own fuel" means only L > Lnuc + Lgrav. "A captured primordial hole makes…" claims a cause, but `Result` doesn't say the hole is captured or that it causes anything. The formal bullets don't overclaim, so I answer YES, but the title should be toned down.
- **From the wild part.** Every conclusion is a modelling axiom applied directly, or the hypothesis passed through:
  - L > Lnuc + Lgrav: the `energy` axiom plus Lacc_b(t) > 0 and nonnegative terms. This is just "luminosity is the sum of its sources" with one positive source.
  - The Eddington-mass bound: the `eddington` axiom times κ, then m_b(t) ≤ m_b(stop) from the `growth` axiom (accretion only adds mass).
  - m_b(stop) < M(stop): this is the `m_lt` axiom.
  - Primordial, ordinary-looking, in the core at stop, and Lacc > 0 all come straight from the hypothesis. "In the core at stop" just applies the CapturedAtBirth clause at t = stop.

  Nothing about what makes Hawking stars wild is derived: no abnormal evolution, no collapse into sub-solar black holes, nothing you could observe. The `demoW 0` counterexample only shows that a hole which doesn't accrete adds no luminosity, which is trivial. This is the hypothesis repackaged with the axioms. Not worth keeping.
- **Novelty.** It's standard in the Hawking-star papers that accretion onto a core black hole adds to the star's luminosity, that it is capped near the Eddington limit, and that the hole grows over the star's life. They go much further, with stellar-evolution models showing fusion shutting down, the star expanding, and "red stragglers." Searched: "Hawking stars primordial black hole Eddington limited accretion luminosity Bellinger Caplan 2023". Relevant results:
  - https://arxiv.org/html/2312.07647v1 (the source paper)
  - https://arxiv.org/html/2406.17052v2 (sub-Chandrasekhar black holes and red stragglers from Hawking stars)
  - https://arxiv.org/pdf/2606.02726 (accretion of PBHs in stellar interiors)
  - https://arxiv.org/pdf/2205.13003 (PBH capture by stars and induced collapse)

Sources:
- [Bellinger et al. / Caplan et al., arXiv:2312.07647](https://arxiv.org/html/2312.07647v1)
- [Sub-Chandrasekhar BHs and red stragglers via Hawking stars, arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
- [Accretion of PBHs in stellar interiors, arXiv:2606.02726](https://arxiv.org/pdf/2606.02726)
- [PBH capture by stars and induced collapse, arXiv:2205.13003](https://arxiv.org/pdf/2205.13003)
