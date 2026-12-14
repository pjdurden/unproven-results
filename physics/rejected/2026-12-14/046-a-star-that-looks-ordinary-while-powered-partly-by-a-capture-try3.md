# A star that looks ordinary while powered partly by a captured primordial hole must end its stellar phase with at least the Eddington mass for that power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [046-a-star-that-looks-ordinary-while-powered-partly-by-a-capture-try3.lean](046-a-star-that-looks-ordinary-while-powered-partly-by-a-capture-try3.lean)

## Result

Some star has the following properties at a time `t` in its stellar phase:

- It looks like a main sequence star of its mass.
- A hole in its core radiates positive accretion power `L_acc`.
- Its nuclear power plus thermal/gravitational power plus `L_acc` is at most its luminosity. So it shines more than its own internal sources can supply.
- Its mass at the **end** of the stellar phase is above the Eddington mass for that earlier accretion power: `κ L_acc(t) < 4πGc M(t_stop)`.

The star loses mass throughout its life. Even so, a mid-life accretion output sets a lower bound on the mass it keeps at the end.

## How it follows from the hypothesis

1. The hypothesis gives a star `s`, a primordial hole `b` captured at birth, and a time `t` in `[birth, stop]` where the star looks ordinary and `L_acc(b, t) > 0`.
2. Capture means the hole is in the core for all of `[tc, stop]`, and `tc ≤ birth ≤ t`. So the hole is in the core at `t`, and also at the final time `stop`.
3. Since the hole is primordial, `formed ≤ tEarly < onset < birth ≤ t`. The growth law therefore applies on the whole interval `(formed, ∞)`. Its rate is `(1 - eff)·acc ≥ 0`, so by the mean value theorem (`monotoneOn_of_deriv_nonneg`) the hole's mass does not decrease there. This gives `m(t) ≤ m(stop)`.
4. At `stop` the hole is still in the core, so the `m_lt` axiom gives `m(stop) < M(stop)`.
5. The Eddington axiom at `t` gives `κ L_acc(t) ≤ 4πGc m(t)`. Chaining this with steps 3 and 4 gives `κ L_acc(t) < 4πGc M(stop)`.
6. The hole is in the core at `t`, so its `L_acc` is one of the non-negative terms in the energy-balance sum. Therefore `Lnuc + Lgrav + L_acc ≤ L`.

## Why the hypothesis is needed

In the toy world `demoW 0` there is no accretion: `L_acc = 0` everywhere. The required `0 < L_acc` fails there, so `Result` fails, and every modelling axiom still holds.

Inside the proof, the parts of the hypothesis do real work:

- **The hole stays in the core until the end of the stellar phase.** Without this, nothing links the hole to `M(stop)`.
- **The hole is primordial.** This makes it older than the star, so the growth law holds at `t` and the mass is monotone on all of `[t, stop]`.
- **An accreting hole sits in the core of an ordinary-looking star.** This is what produces the luminosity excess.

```lean
/-- Some star, at a time when it looks like a main sequence star, has a hole in its core with
positive accretion power. Its nuclear plus thermal power plus that accretion power does not
exceed its luminosity, and its mass at the end of the stellar phase exceeds the Eddington mass
of that accretion power. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ 0 < w.D.Lacc b t ∧
    w.D.Lnuc s t + w.D.Lgrav s t + w.D.Lacc b t ≤ w.D.L s t ∧
    w.D.kappa * w.D.Lacc b t < 4 * Real.pi * w.D.G * w.D.c * w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
1. MATCH fails. The English summary claims more than `Result` says.
   - The headline says "a captured primordial hole." `Result` doesn't mention Primordial or CapturedAtBirth.
   - The summary says "a hole in its core radiates..." `Result` doesn't contain InCore. Hole `b` can be any hole anywhere, and nothing ties `b` to star `s` except the inequalities.
   - "So it shines more than its own internal sources can supply" is wrong. Lnuc + Lgrav + Lacc ≤ L is just the energy-balance axiom with the other terms dropped. The accretion is itself an internal source, so there is no excess.
   - "At least the Eddington mass" doesn't match the strict `<`. That one is minor.

2. FROM_WILD fails. `Result` is the modelling axioms chained together, with the wild part of the hypothesis used only for bookkeeping. The steps are:
   - `eddington`: κ L_acc ≤ 4πGc m(t)
   - `growth` plus the nonnegativity of `acc` and `1 - eff`: m(t) ≤ m(stop)
   - `m_lt`: m(stop) < M(stop)
   - `energy` with an indicator sum of nonnegative terms: Lnuc + Lgrav + L_acc ≤ L

   "Primordial" only puts `formed` before `t` so the growth law applies. Any hole that formed earlier would do, including one formed in an ordinary stellar collapse. "Captured at birth" only keeps the hole in the core at `stop`, which is what makes `m_lt` apply. Any hole that sits in the core from `t` to `stop` would do. Neither the primordial origin nor the capture at star formation does any physical work. The physics content is "an Eddington-limited hole lighter than its host," which holds by construction. The `notAlways` example only shows that 0 < L_acc fails without accretion. That is a non-triviality check, not evidence that the result depends on the wild claim. The statement about M(stop) carries no new information: it follows from `m_lt` plus monotone growth, and the `M_anti` axiom plays no part.

3. NOVELTY: KNOWN. Hawking-star models already cap the hole's luminosity at the lower of the convection-limited Bondi value and the Eddington value, following Ball (2012) and the extension to Hawking stars by Bellinger et al. 2023 (described in arXiv:2406.17052). With m < M, it is standard that the accretion luminosity stays below the star's Eddington luminosity. Search: "Hawking stars black hole core Eddington limited accretion luminosity Bellinger Caplan 2023".

Verdict: not worth keeping. The English overstates `Result`, and `Result` is a corollary of the axioms dressed up in the hypothesis's language.

Sources:
- [Formation of Sub-Chandrasekhar Mass Black Holes and Red Stragglers via Hawking Stars (arXiv:2406.17052)](https://arxiv.org/pdf/2406.17052)
- [Eddington luminosity (Wikipedia)](https://en.wikipedia.org/wiki/Eddington_luminosity)
- [Hypothesis source, arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
