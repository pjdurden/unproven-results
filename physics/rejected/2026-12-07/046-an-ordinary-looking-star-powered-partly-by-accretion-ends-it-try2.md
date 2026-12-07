# An ordinary-looking star powered partly by accretion ends its life heavier than the Eddington mass of that accretion power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-powered-partly-by-accretion-ends-it-try2.lean](046-an-ordinary-looking-star-powered-partly-by-accretion-ends-it-try2.lean)

## Result
Some star contains a black hole and, at some time t in its life, looks like an ordinary main-sequence star while that hole radiates accretion power Lacc(t) > 0. For this star and hole:

1. The hole existed before the star's cloud began to collapse.
2. The hole is still inside the core when the stellar phase ends.
3. Over the whole life of the star, from cloud collapse to the end, the hole's mass and the star's mass obey this ordered chain:

 m(onset) ≤ m(t), κ·Lacc(t)/(4πGc) ≤ m(t) ≤ m(stop) < M(stop) ≤ M(t).

In particular, after all of its mass loss, the star's final mass is still larger than the Eddington mass κ·Lacc(t)/(4πGc) set by the accretion power seen at the ordinary-looking epoch.

## How it follows from the hypothesis
1. Primordial origin gives formed(b) ≤ tEarly < onset(s). So the hole is older than the collapsing cloud. It also means the growth law applies at every time from onset onward.
2. From the growth law, dm/dt = (1 − eff)·acc ≥ 0 on (formed, ∞), because eff < 1 and acc ≥ 0. The monotonicity theorem (`monotoneOn_of_deriv_nonneg`) then says m is nondecreasing on (formed, ∞), which contains onset, t and stop by step 1. This gives m(onset) ≤ m(t) ≤ m(stop).
3. Capture at birth gives a time tc ≤ birth after which the hole stays in the core until stop. So the hole is in the core both at t and at stop.
4. At t the hole is in the core, so the Eddington bound applies. Rearranging it (κ > 0, 4πGc > 0) gives κ·Lacc(t)/(4πGc) ≤ m(t).
5. At stop the hole is still in the core (step 3), so m(stop) < M(stop).
6. Stars only lose mass after birth, so M(stop) ≤ M(t).

## Why the hypothesis is needed
In the toy world `demoW 0` every modelling axiom holds, but no hole ever accretes. So the conjunct 0 < Lacc fails and Result is false (`needs`).

Each wild ingredient does real work in the proof:
- **Primordial origin** places the hole before the collapse. It also makes the growth law, and so the monotone mass, available from the onset of collapse.
- **Capture with persistence** keeps the hole in the core until stop, which is what allows the final mass comparison.
- **The accretion power at the ordinary-looking epoch** supplies the Eddington mass that the dying star must exceed.

```lean
/-- A star that looks ordinary while a hole in it radiates accretion power `Lacc b t > 0`:
the hole predates the collapse of the star's cloud, is still in the core when the stellar
phase ends, and the masses satisfy
`m(onset) ≤ m(t)`, `κ Lacc(t) / (4πGc) ≤ m(t) ≤ m(stop) < M(stop) ≤ M(t)`. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ), t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧ w.D.formed b < w.D.onset s ∧ w.D.InCore s b (w.D.stop s) ∧
    0 < w.D.Lacc b t ∧
    w.D.m b (w.D.onset s) ≤ w.D.m b t ∧
    w.D.kappa * w.D.Lacc b t / (4 * Real.pi * w.D.G * w.D.c) ≤ w.D.m b t ∧
    w.D.m b t ≤ w.D.m b (w.D.stop s) ∧
    w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s) ∧
    w.D.M s (w.D.stop s) ≤ w.D.M s t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Why MATCH is NO.** The core of the English claim is right: formed < onset, the hole is in the core at stop, and the inequality chain matches. The English goes further in two places. First, it says the chain holds "over the whole life of the star, from cloud collapse to the end." Result only compares three moments: onset, the one chosen time t, and stop. It says nothing about the times in between, and nothing about M at onset or before birth. Second, it reads "contains a black hole" and "existed before collapse" as if they were the Hypothesis's primordial capture. Result drops both Primordial and CapturedAtBirth, so it is a weaker statement than the English story suggests.
- **Why FROM_WILD is NO.** Every step after unpacking the Hypothesis is a modelling axiom:
  - κLacc/(4πGc) ≤ m(t) is the `eddington` axiom rearranged.
  - m(stop) < M(stop) is the `m_lt` axiom.
  - M(stop) ≤ M(t) is `M_anti`.
  - m(onset) ≤ m(t) ≤ m(stop) is `growth`, with `eff_lt` and `acc_nonneg`, plus the monotonicity theorem.

  The wild ingredients do only bookkeeping. "Primordial" just supplies formed ≤ tEarly < onset, which the `early` axiom turns into an order of times. "Captured" just supplies InCore at t and at stop, so that the two axioms apply there. 0 < Lacc and OrdinaryLooking are copied straight from the Hypothesis. The headline, "the final star mass exceeds the Eddington mass," is just the assumed Eddington cap joined to the assumption that the hole is lighter than the star. It contains no physics about Hawking stars. Any hole sitting in any core under these axioms would give the same chain. Nothing here uses the hole being primordial or capture at birth in an essential way. Swap in a hole that formed late but sits in the core at both t and stop, with formed < onset, and the proof goes through unchanged.
- **Physics caveat.** The literature questions whether the Eddington cap even applies to these accretion flows. Optically thick cores can carry the energy by convection, and one 2026 paper says the Eddington limit is irrelevant in the optically thin regime. So the key axiom is itself doubtful, and the "result" adds nothing beyond it.
- **Novelty.** I ran one search, for Hawking stars, primordial black holes and Eddington-limited accretion in stellar cores. No paper states this specific inequality chain. That is because it is trivial: the hole being lighter than the star and Eddington-limited accretion are standard assumptions in Bellinger et al. 2023 and in the papers that build on it. My search did not bring up the Bellinger et al. 2023 paper itself, so I only know what it says from the papers that cite it.
- **Verdict.** Not worth keeping: the Result is the axioms chained together, wrapped in the Hypothesis.

Sources:
- [arXiv 2312.07647 (Is there a black hole in the center of the Sun?)](https://arxiv.org/html/2312.07647v1)
- [Formation of Sub-Chandrasekhar Mass Black Holes and Red Stragglers via Hawking Stars](https://arxiv.org/html/2406.17052v2)
- [Accretion of Primordial Black Holes in Stellar Interiors](https://arxiv.org/pdf/2606.02726)
- [The Life and Death of Stars That Capture Primordial Black Holes](https://arxiv.org/pdf/2606.02700)
- [Primordial black holes capture by stars and induced collapse to low-mass stellar black holes](https://arxiv.org/pdf/2205.13003)
