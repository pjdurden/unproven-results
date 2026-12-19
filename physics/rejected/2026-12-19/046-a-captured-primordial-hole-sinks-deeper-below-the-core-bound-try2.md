# A captured primordial hole sinks deeper below the core boundary between collapse onset and stellar birth

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-sinks-deeper-below-the-core-bound-try2.lean](046-a-captured-primordial-hole-sinks-deeper-below-the-core-bound-try2.lean)

## Result
In any world where the hypothesis holds, there is a star and a black hole whose depth below the star's core boundary is strictly greater at the star's birth than at the onset of its cloud's collapse. Depth here means core radius minus the hole's distance from the centre. Put another way, the hole moved toward the centre by more than the core boundary moved in. This holds whatever the core does in between: it may shrink, stay fixed or grow, and the hole may start anywhere outside it.

## How it follows from the hypothesis
1. The hypothesis gives a star `s` and a hole `b` with `formed b ≤ tEarly` (primordial). The axiom `early` gives `tEarly < onset s`, so the hole already exists, strictly, at the onset of collapse.
2. Capture says the hole is in the core on all of `[tc, stop s]`, where `tc ≤ birth s < stop s`. So it is in the core at birth: `sep_birth + 2G m_birth / c² < coreR_birth`.
3. Capture also says the hole is not in the core at onset. Since it already exists then (step 1), the reason has to be geometric: `coreR_onset ≤ sep_onset + 2G m_onset / c²`. Without step 1 it could simply mean the hole had not formed yet.
4. Holes only gain mass. Growth gives the derivative `(1 - eff) acc ≥ 0` at every time after formation. So `m b` is monotone on `(formed b, ∞)` by the mean value theorem (`monotoneOn_of_deriv_nonneg`). That interval contains both onset and birth, so `m_onset ≤ m_birth`.
5. Putting these together: `coreR_onset - sep_onset ≤ 2G m_onset/c² ≤ 2G m_birth/c² < coreR_birth - sep_birth`.

## Why the hypothesis is needed
Both parts of the wild claim are used.
- **Primordial origin (step 1).** Without it, a hole formed between onset and birth satisfies "not in the core at onset" just by not existing yet. Its recorded position at onset is then unconstrained, for example sitting at the centre of a large core, and the inequality can fail.
- **Capture (steps 2 and 3).** This supplies both the outside-at-onset and inside-at-birth conditions.
- **Monotone horizon growth (step 4).** This is what turns those two horizon-sized conditions into a statement about positions alone.

Nothing else in `World` forces any hole to approach any star. In the world with no stars and no holes, every axiom holds and the Result fails (theorem `needs`).

```lean
/-- Some black hole's depth below some star's core boundary (core radius minus the hole's
distance from the centre) is strictly larger at the birth of the star than at the onset of
collapse of its parent cloud. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    w.D.coreR s (w.D.onset s) - sep (w.D.pos b (w.D.onset s)) (w.D.centre s (w.D.onset s)) <
      w.D.coreR s (w.D.birth s) - sep (w.D.pos b (w.D.birth s)) (w.D.centre s (w.D.birth s))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The body text states Result accurately: there exist some star s and some hole b whose depth at birth is greater than at onset. The headline overclaims, though. It says "A captured primordial hole sinks deeper", but Result says nothing about b being captured or primordial. Any hole and any star will do, and that is a weaker statement than the title. The line "this holds whatever the core does… the hole may start anywhere outside it" is commentary about the proof, not part of Result. Being hostile, I count the headline mismatch against it.
- **FROM_WILD:** Result is close to a restatement of the definition `CapturedAtBirth`: the hole is outside the core at onset and inside it at birth, so its depth below the core boundary went up. The horizon-radius term needs `growth` to make mass non-decreasing, and that is a modelling axiom, not the hypothesis. "Primordial" is used only for bookkeeping: it makes the hole exist at onset so that "not InCore" is about geometry. That is an artefact of how `InCore` is built, not physics. The genuinely wild parts of the hypothesis are never used: the star looks ordinary, accretion powers part of its luminosity, and the shine-while-being-eaten behaviour (`OrdinaryLooking`, `0 < Lacc < L`, `energy`, `eddington`). What is left is "something that enters a region got closer to its interior". That is trivial and not a physical consequence of Hawking stars.
- **NOVELTY:** The literature already says this, qualitatively and with dynamics behind it. A PBH bound to a star during formation sinks to the centre through dynamical friction and then feeds there. It is in Bellinger et al. 2023 ([arXiv:2312.07647](https://arxiv.org/abs/2312.07647), [MIT news](https://physics.mit.edu/news/what-happens-to-a-star-that-captures-a-primordial-black-hole/)), in Esser/Tinyakov-type capture work ([arXiv:2205.13003](https://arxiv.org/pdf/2205.13003)), in [arXiv:2606.02700](https://arxiv.org/pdf/2606.02700), and in [Springer s10509-024-04270-1](https://link.springer.com/article/10.1007/s10509-024-04270-1). Here it is weakened to a single inequality.
- **Other:** The theorem `needs` cited in the English is not in the material provided. I did not check it.
- **Search run:** "primordial black hole captured during star formation sinks to core Hawking stars".
- **Verdict:** Not worth keeping.
