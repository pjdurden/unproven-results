# A normal-looking star with accretion power P keeps a black hole of at least κP/(4πGc) in its core until it dies, and never weighs less than that

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [046-a-normal-looking-star-with-accretion-power-p-keeps-a-black-h-try3.lean](046-a-normal-looking-star-with-accretion-power-p-keeps-a-black-h-try3.lean)

## Result
Some star does all of the following:
- At some time t in its life it looks like an ordinary main-sequence star.
- At that time a black hole in it radiates accretion power P > 0.

From this the result shows two things:
1. **At the end of the stellar phase** the same hole is still inside the star's core, horizon included, and its mass is at least κP/(4πGc). That is the Eddington mass for the power P. In Lean this appears as 4πGc·m(stop) ≥ κP.
2. **At every moment of the star's life**, from birth to the end, the star's total mass is strictly above κP/(4πGc). This includes the time before t, before the accretion was seen.

So one snapshot of accretion power in a normal-looking star bounds two things:
- the mass of the black hole the star still holds when the stellar phase ends;
- the star's mass over its whole history.

## How it follows from the hypothesis
1. The hypothesis gives a star s and a hole b. The hole is primordial, so formed(b) ≤ tEarly. It was captured at birth: there is a time tc ≤ birth(s) after which the hole stays in the core until stop(s). It also gives a time t in [birth, stop] where s looks ordinary and Lacc_b(t) > 0.
2. The chain formed(b) ≤ tEarly < onset < birth ≤ t ≤ stop puts both t and stop(s) after the hole formed.
3. **Mass never decreases.** On (formed(b), ∞) the hole's mass m_b has derivative (1 − eff)·acc, which is ≥ 0 because eff < 1 and acc ≥ 0. By the monotonicity theorem for nonnegative derivatives (`monotoneOn_of_deriv_nonneg`), m_b is monotone there. So m_b(t) ≤ m_b(stop).
4. **The hole stays in the core.** Capture at birth gives tc ≤ birth ≤ t, so the hole is in the core at t. The same argument puts it in the core at stop(s).
5. **Eddington limit at t.** Since the hole is in the core at t, Lacc_b(t) ≤ 4πGc·m_b(t)/κ, so κ·Lacc_b(t) ≤ 4πGc·m_b(t). Step 3 then gives κ·Lacc_b(t) ≤ 4πGc·m_b(stop).
6. **The star outweighs the hole.** At stop the hole is in the core, so m_b(stop) < M_s(stop). The star only loses mass, so M_s(stop) ≤ M_s(t') for every t' in [birth, stop]. Chaining these with step 5 gives κ·Lacc_b(t) < 4πGc·M_s(t') for every t'.

## Why the hypothesis is needed
The result only exists if some star, while looking ordinary, has a black hole in its core with positive accretion power. Remove that and nothing guarantees any hole persists to the end of a star's life, or any lower bound on a stellar mass.

Concretely, take the model world `demoW 0`. Every axiom holds, but the accretion rate is zero, so no star has positive accretion power and `Result` fails (`needs`).

When the hypothesis holds, each part of it is used:
- **Capture at birth** keeps the hole in the core both at t and at stop. That is what lets the Eddington bound at t and the hole-lighter-than-star bound at stop apply.
- **Primordial origin** places the formation time before t. That is what lets monotone growth carry the bound from t forward to stop.
- **Positive accretion** is what makes the bound nontrivial.

```lean
/-- A star that looks ordinary while a hole accretes in it with power `P` still holds that hole
in its core at the end of the stellar phase, with Eddington mass at least `κ P / (4 π G c)`,
and its own mass exceeds that value at every moment of its life. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ w.D.OrdinaryLooking s t ∧
    0 < w.D.Lacc b t ∧
    w.D.InCore s b (w.D.stop s) ∧
    w.D.kappa * w.D.Lacc b t ≤ 4 * Real.pi * w.D.G * w.D.c * w.D.m b (w.D.stop s) ∧
    ∀ t' ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      w.D.kappa * w.D.Lacc b t < 4 * Real.pi * w.D.G * w.D.c * w.D.M s t'
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English claims more than `Result` says:
  - **The hole at time t.** The English says "a black hole *in it* radiates accretion power P" at time t. `Result` only requires `0 < Lacc b t`. It never says hole b is in star s, or in its core, at t. Nothing in `Result` connects b to s at t at all.
  - **"Until it dies."** The headline says the star "keeps a black hole… in its core until it dies". `Result` only says `InCore s b (stop s)` at the single instant `stop`. It does not say the hole stays in the core over [t, stop]. Also, `stop` is "end of the stellar phase", which is not the same thing as death or collapse.
  - **"Never weighs less than that".** This one is fine, since `Result` gives strict > for all t' in [birth, stop]. It does not rescue the two overclaims above.
- **FROM_WILD fails.** Once the hole is in the core, the bound is just the Eddington limit, which is a modelling axiom (`eddington`). The other steps are also axioms or standard maths:
  - growth is monotone because of `growth`, `eff_lt` and `acc_nonneg`, plus a standard monotonicity theorem;
  - the hole is lighter than the star because of `m_lt`;
  - the star only loses mass because of `M_anti`.

  The wild content is that primordial holes are captured at birth and power ordinary-looking stars. The proof uses it only for bookkeeping:
  - "Primordial" only provides formed ≤ t. That ordering can come from InCore at t alone, which already gives formed ≤ t.
  - "Captured at birth" only provides InCore at t and at stop.
  - "Ordinary-looking" is passed straight through to `Result` and never used.

  So the hypothesis supplies the setup, and nothing in the conclusion depends on the hole being primordial. Any hole in any star's core would give the same bound. The `needs` witness (`demoW 0`) only shows that `Lacc > 0` matters, and that condition is trivial.
- **NOVELTY: known.** The bound M_BH ≥ κL/(4πGc) is the textbook Eddington mass. The Hawking-star literature uses exactly L_E = 4πGcM_BH/κ as the cap on the hole's luminosity (Bellinger et al. 2023, and Caplan et al. 2024 in the ultra-faint dwarf paper). That "star mass > hole mass > Eddington mass" is trivial, and so is carrying it to the end of the stellar phase. The 2026 interior-accretion paper even questions whether the Eddington cap applies in some regimes, which weakens the physical assumption the result rests on.
- **Searches:** I ran one: "Hawking stars primordial black hole Eddington limit minimum mass accretion luminosity Bellinger Caplan". Results:
  - [arXiv 2312.07647](https://arxiv.org/abs/2312.07647)
  - [arXiv 2406.17052](https://arxiv.org/html/2406.17052v2)
  - [arXiv 2606.02726](https://arxiv.org/pdf/2606.02726)
  - [Springer s10509-024-04270-1](https://link.springer.com/content/pdf/10.1007/s10509-024-04270-1.pdf)
- **Verdict:** don't keep it. It is the Eddington limit restated with the wild hypothesis wrapped around it, and the English claims more than the theorem says.
