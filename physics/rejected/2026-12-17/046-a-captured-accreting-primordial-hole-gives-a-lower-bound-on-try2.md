# A captured, accreting primordial hole gives a lower bound on its host star's final mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [046-a-captured-accreting-primordial-hole-gives-a-lower-bound-on-try2.lean](046-a-captured-accreting-primordial-hole-gives-a-lower-bound-on-try2.lean)

## Result
There is a star `s` and a black hole `b` with the following properties:
- At some time `t` in the star's life, accretion onto `b` gives off positive power `Lacc(t)`.
- `b` already had positive mass when the star's cloud began to collapse.
- `b`'s mass never decreases from that onset to the end of the star's life.
- At the end of the star's life, `b`'s mass is bounded on both sides:

  κ·Lacc(t) / (4πGc) ≤ m_b(stop) < M_s(stop).

Put simply, measuring the accretion power at one time tells you something about the end of the star's life. The hole that remains is at least as heavy as the Eddington mass of that power, κ·Lacc(t)/(4πGc). The star's final mass is larger than both.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a primordial hole `b` (`formed b ≤ tEarly`) captured by star `s`. Capture means there is a time `tc ≤ birth` such that `b` is in the core for every time in `[tc, stop]`. It also gives a time `t` in `[birth, stop]` with `0 < Lacc b t`.
2. Since `b` is primordial and `tEarly < onset < birth ≤ t ≤ stop`, the hole formed strictly before the onset of collapse, before `t`, and before `stop`.
3. The `growth` law holds at every time after formation, and since `eff < 1` and `acc ≥ 0` the derivative is never negative. Mathlib's monotonicity-from-derivative theorem on the convex set `(formed b, ∞)` then shows that the hole's mass never decreases after formation.
4. By `m_pos`, the hole's mass is positive at the onset of collapse (step 2). By step 3, `m(onset) ≤ m(stop)` and `m(t) ≤ m(stop)`.
5. Capture holds until `stop`, so `b` is in the core both at `t` and at `stop`.
6. Apply the Eddington limit at `t` and multiply through by `κ > 0`. This gives `κ·Lacc(t) ≤ 4πGc·m(t)`. With step 4 this becomes `κ·Lacc(t) ≤ 4πGc·m(stop)`.
7. Apply `m_lt` at `stop`, where the hole is still in the core (step 5). This gives `m(stop) < M(stop)`.

## Why the hypothesis is needed
In the model `demoW 0` every modelling assumption holds, but nothing accretes, so `Lacc = 0` and `Result` fails. The bound on the final mass only says something if some hole was accreting with positive power. The proof also uses two other parts of the hypothesis:
- Capture keeps the hole in the core until `stop`. Without that, `m_lt` and Eddington could not be applied at the end of the star's life.
- The hole being primordial means it already has positive mass at the onset of collapse.

```lean
/-- Some star has, at some time in its life, positive accretion power from a hole `b`. That hole
already had positive mass when the star's cloud began to collapse, never lost mass up to the end of
the stellar phase, and at that end has a mass of at least the Eddington mass of the earlier
accretion power and less than the star's final mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ 0 < w.D.Lacc b t ∧
      0 < w.D.m b (w.D.onset s) ∧ w.D.m b (w.D.onset s) ≤ w.D.m b (w.D.stop s) ∧
      w.D.kappa * w.D.Lacc b t ≤ 4 * Real.pi * w.D.G * w.D.c * w.D.m b (w.D.stop s) ∧
      w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH fails.** The English summary and the Lean docstring both say that b's mass "never decreases from that onset to the end of the star's life" ("never lost mass up to the end of the stellar phase"). But `Result` only states one inequality: `m b (onset s) ≤ m b (stop s)`. That inequality doesn't rule out the mass dipping and recovering in between. So the English claims monotonicity over the whole interval, which `Result` does not contain. The proof establishes monotonicity in step 3, but the claim is about what `Result` says, and it doesn't say that. The rest matches. `κ·Lacc ≤ 4πGc·m(stop)` is equivalent to the stated Eddington-mass form because G, c and κ are positive. And `m(stop) < M(stop)` does give the title's "lower bound on host star's final mass."

**2. FROM_WILD fails.** The conclusion is just three things joined together:
- the `eddington` assumption, used at time t;
- monotone hole growth, which follows from the `growth`, `eff_lt` and `acc_nonneg` assumptions;
- the `m_lt` assumption, used at `stop`.

None of these is the wild claim. The proof only uses the hypothesis to provide a hole that is in the core from t to `stop` and has `Lacc > 0`.
- **"Ordinary-looking":** never used. This was the actually surprising content (a star that looks normal while partly powered by accretion).
- **"Primordial":** only used to get `formed < onset`, so that `m_pos` gives positive mass at the onset. Any hole that formed before the cloud began collapsing would do, so the cosmological origin plays no role.
- **"Captured at birth":** only used to keep the hole in the core until `stop`. Any hole that sits in the core from t to `stop` would work.

The result therefore holds for any accreting hole sitting in a stellar core under these modelling axioms. It is a direct consequence of the Eddington limit plus non-negative growth, with the wild parts of the hypothesis used only decoratively. The `notAlways` witness only shows that `Lacc > 0` is needed. That is a triviality, not evidence that the result depends on the wild hypothesis.

**3. NOVELTY: KNOWN.** Bounding a hole's mass from below by the Eddington mass of its accretion power (M ≥ κL/(4πGc)) is textbook. Work on Hawking stars and black holes in stellar interiors already discusses Eddington-limited accretion onto these holes explicitly (e.g. the thesis below compares Bondi and Eddington rates). Search: "Hawking stars primordial black hole core Eddington limited accretion Bellinger Caplan 2023".

Verdict: not worth keeping.

Sources:
- [arXiv 2312.07647 (Bellinger et al., Hawking stars)](https://arxiv.org/html/2312.07647v1)
- [Accretion of Primordial Black Holes in Stellar Interiors (arXiv 2606.02726)](https://arxiv.org/pdf/2606.02726)
- [PhD Thesis: PBHs and stars in ultra-faint dwarf galaxies (arXiv 2612.16062)](https://arxiv.org/pdf/2612.16062)
- [Sub-Chandrasekhar BHs via Hawking Stars (arXiv 2406.17052)](https://arxiv.org/html/2406.17052v2)
- [PBH capture by stars (arXiv 2205.13003)](https://arxiv.org/pdf/2205.13003)
