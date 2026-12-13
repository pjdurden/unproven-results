# A captured primordial hole makes an ordinary-looking star radiate more than its nuclear and thermal power

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-makes-an-ordinary-looking-star-ra-try3.lean](046-a-captured-primordial-hole-makes-an-ordinary-looking-star-ra-try3.lean)

## Result
Some star has all of the following properties:
- There is a black hole that formed before the star's parent cloud began to collapse. The hole already had positive mass at that onset. At onset it lay geometrically outside the star's core: the distance from the hole to the cloud centre plus the hole's Schwarzschild radius was at least the core radius.
- At some time in the star's life, the star's radius and luminosity both lie within the observational scatter of the main sequence for its mass. At that time the same hole has its horizon inside the core and radiates positive accretion power.
- At that time the star radiates strictly more than its nuclear power plus its thermal and gravitational power. The gap is at least the hole's accretion power.

In the model, the fuel and thermal reservoirs drain at rate `Lnuc + Lgrav`. So the result says the star shines faster than its internal reservoirs drain, even though its surface observables look normal. This is a "missing energy" signature that stellar population tests could look for.

## How it follows from the hypothesis
1. The hypothesis gives a star `s`, a hole `b` and a time `t` in the star's life. `b` is primordial and captured at birth, the star looks ordinary at `t`, and `0 < Lacc b t`.
2. Primordial gives `formed b ≤ tEarly`, and `early` gives `tEarly < onset s`. So `formed b < onset s`, and `m_pos` gives positive mass at onset.
3. Capture says `¬ InCore s b (onset s)`. The hole already exists at onset (step 2), so the first part of `InCore` holds. Therefore the second part must fail, which gives `coreR ≤ sep + 2Gm/c²` at onset.
4. Capture gives a time `tc ≤ birth s` after which the hole stays in the core until `stop s`. Since `birth s ≤ t`, the hole is in the core at `t`.
5. Every accretion power `eff · acc · c²` is nonnegative, so every term of the indicator sum in `energy` is nonnegative. The term for `b` equals `Lacc b t` because `b` is in the core at `t`. By `Finset.single_le_sum`, the sum is at least `Lacc b t`.
6. Then `energy` gives `L - (Lnuc + Lgrav) ≥ Lacc b t > 0`.

## Why the hypothesis is needed
Theorem `needs` uses the World `demoW 0` from the frozen file. That world satisfies every modelling axiom, but its hole does not accrete. There, at every time in the star's life, `L = 1 = Lnuc + Lgrav`, so the strict excess fails and `Result` fails.

The excess comes only from accretion onto a hole in the core at a time when the star looks ordinary, which is exactly what the hypothesis supplies. Primordiality is what turns "not in the core at onset" into a geometric statement: without it, the hole might simply not have existed yet. The clause `Lacc < L` of the hypothesis is not used.

```lean
/-- Some star, at a time when it looks like an ordinary main sequence star, radiates strictly
more than its nuclear plus thermal and gravitational power, by at least the positive accretion
power of a black hole in its core; that hole formed before the parent cloud began collapsing,
had positive mass then, and lay outside the core at that onset. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    w.D.formed b < w.D.onset s ∧ 0 < w.D.m b (w.D.onset s) ∧
    w.D.coreR s (w.D.onset s) ≤
      sep (w.D.pos b (w.D.onset s)) (w.D.centre s (w.D.onset s))
        + 2 * w.D.G * w.D.m b (w.D.onset s) / w.D.c ^ 2 ∧
    ∃ t ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      w.D.OrdinaryLooking s t ∧ w.D.InCore s b t ∧
      0 < w.D.Lacc b t ∧
      w.D.Lacc b t ≤ w.D.L s t - (w.D.Lnuc s t + w.D.Lgrav s t) ∧
      w.D.Lnuc s t + w.D.Lgrav s t < w.D.L s t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The body of the English text tracks `Result` clause by clause. The title doesn't. It says "A *captured primordial* hole makes an ordinary-looking star radiate more…", but `Result` asserts neither. `Result` drops `Primordial` (it only says `formed b < onset s`). It also drops `CapturedAtBirth`: there is nothing saying the hole stays in the core from some time ≤ birth until `stop`, only that it is in the core at the single time `t`. The title causal word "makes" is also an addition. Being in the core at one time after being outside at onset is not capture at birth. The English also cites a theorem `needs` that isn't shown; I'm taking it on trust. A hostile referee should reject the headline.
- **FROM_WILD.** The "missing energy" conclusion is just the modelling axiom `energy` applied to a hole in the core with `Lacc > 0`. You only need nonnegative indicator terms and `single_le_sum`. The hypothesis supplies the witnesses (s, b, t, OrdinaryLooking, Lacc > 0, InCore at t) and then they are restated. Primordiality only becomes "formed before onset" via `early`, and capture only becomes "outside at onset, inside at t". Those are definitional unpacking steps with no physical content. The result is the hypothesis repackaged plus the energy-balance axiom: "if an accreting hole sits in the core, accretion adds to luminosity." That is true by construction of `energy`, not because the wild claim is true. The `demoW 0` counterexample only shows that `Lacc > 0` matters, and that is trivial. The English itself admits the clause `Lacc < L` goes unused.
- **NOVELTY.** "Hawking stars" whose luminosity is partly powered by core accretion, while they stay main-sequence-like, is exactly the premise of Bellinger et al. 2023 and Caplan, Bellinger & Santarelli. The extra luminosity beyond nuclear power is the defining feature in those papers, not a new signature. Follow-ups already study the observational consequences: red stragglers and sub-solar black holes in ultra-faint dwarfs, and accretion efficiency in stellar interiors.
- **Verdict: not worth keeping.** It is a tautology of the energy axiom dressed up as a consequence of the hypothesis.
- **Search:** "Hawking stars primordial black hole stellar core accretion luminosity Bellinger Caplan 2023".

Sources:
- [arXiv:2312.07647 – Is there a black hole in the center of the Sun?](https://arxiv.org/abs/2312.07647v1)
- [Springer, Astrophys. Space Sci. (Caplan, Bellinger & Santarelli)](https://link.springer.com/article/10.1007/s10509-024-04270-1)
- [arXiv:2406.17052 – Sub-Chandrasekhar BHs and red stragglers via Hawking stars](https://arxiv.org/html/2406.17052v2)
- [arXiv:2606.02726 – Accretion of PBHs in stellar interiors](https://arxiv.org/pdf/2606.02726)
