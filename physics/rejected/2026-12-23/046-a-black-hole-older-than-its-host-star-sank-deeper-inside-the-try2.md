# A black hole older than its host star sank deeper inside the core boundary while the cloud collapsed

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [046-a-black-hole-older-than-its-host-star-sank-deeper-inside-the-try2.lean](046-a-black-hole-older-than-its-host-star-sank-deeper-inside-the-try2.lean)

## Result
Some star has a black hole in its core that formed before the star's cloud began to collapse. For this pair, call the depth at time t the core radius minus the distance from the hole to the star's centre. That depth was strictly larger at some moment τ, with onset < τ ≤ birth, than it was at the onset of collapse.

So the hole was not formed in place inside the core. In the frame of the core boundary, it moved inward during the collapse.

## How it follows from the hypothesis
1. The Hypothesis gives a star s and a hole b. b is primordial (formed ≤ tEarly) and captured at birth: b is not in the core at onset, and some tc in [onset, birth] has b in the core for all of [tc, stop].
2. The `early` axiom gives tEarly < onset, so formed < onset. The hole already exists when collapse begins.
3. b is in the core at tc, but not at onset, so tc ≠ onset and onset < tc.
4. At onset the hole exists, and "not in core" must fail at the horizon condition. That gives coreR(onset) ≤ sep(onset) + 2Gm(onset)/c².
5. Mass monotonicity: for every t > formed, the `growth` axiom gives the derivative (1 − eff)·acc, which is ≥ 0 by `eff_lt` and `acc_nonneg`. This also makes m continuous on [onset, tc]. The mean value theorem (`exists_hasDerivAt_eq_slope`) then gives m(onset) ≤ m(tc). This step needs the hole to exist at onset, which is step 2.
6. So the horizon radius did not shrink: 2Gm(onset)/c² ≤ 2Gm(tc)/c².
7. "In core" at tc gives sep(tc) + 2Gm(tc)/c² < coreR(tc). Chaining 4, 6 and 7: depth(onset) ≤ 2Gm(onset)/c² ≤ 2Gm(tc)/c² < depth(tc). Take τ = tc.

## Why the hypothesis is needed
The primordial origin does real work. Without it, the hole could form during the collapse, between onset and birth, already sitting at the centre. "Not in core at onset" would then hold for free, because the hole does not exist yet, and nothing would have to move.

The world `situW` is built that way. The hole forms at time 7/2, between onset 3 and birth 4, right at the centre. It stays in the core, accretes, and makes up part of the luminosity. The geometry never changes, so the depth is constant and Result fails. `needs` proves this.

```lean
/-- How far inside the core boundary the hole lies: core radius minus distance to the centre. -/
def depth (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.coreR s t - sep (D.pos b t) (D.centre s t)

/-- Some star hosts a hole that formed before the collapse of its cloud began, and at some
moment after onset and no later than birth, the hole lies strictly deeper inside the core
boundary than it did at onset. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH), w.D.formed b < w.D.onset s ∧
    ∃ τ ∈ Set.Ioc (w.D.onset s) (w.D.birth s),
      depth w.D s b (w.D.onset s) < depth w.D s b τ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.** The English says more than `Result` does, in two places.
- It says "Some star has a black hole **in its core**." `Result` never says the hole is in the core at any time. It only says `formed b < onset s` and that `depth` grew from onset to some τ in (onset, birth]. That is true of the Hypothesis witness, but it is not part of `Result`.
- It says "So the hole was not formed in place … it moved inward during the collapse." `depth = coreR − sep`, so `depth` can grow because `coreR` grows while the hole stays still. The hedge "in the frame of the core boundary" admits this, but "moved inward" still reads as motion of the hole, which `Result` does not imply. The headline "sank deeper" has the same problem.

**FROM_WILD: NO.** `Result` is a near-trivial unpacking of the definitions in `CapturedAtBirth` plus the `growth` modelling assumption.
- If the hole exists and is "not InCore" at onset, then `depth(onset) ≤ r_s(onset)`. If it is InCore at tc, then `depth(tc) > r_s(tc)`. With r_s non-decreasing (from `growth`, `eff_lt`, `acc_nonneg` and the mean value theorem), you get `depth(onset) < depth(tc)`. In other words, "outside, then inside" implies "deeper".
- The "primordial" clause only supplies `formed < onset`. That is used to rule out a hole that doesn't yet exist at onset. Any hole formed before onset would do just as well, primordial or not.
- None of the wild content is used: no ordinary appearance, no `Lacc > 0`, no partial accretion power, no Eddington-limited Hawking-star behaviour. The `situW`/`needs` argument only shows that the formation-time clause matters. It doesn't show that the Hawking-star physics matters.
- So `Result` restates part of the capture definition, an instantiated special case.

**NOVELTY: KNOWN.** That a PBH captured during star formation ends up at, or sinks to, the stellar core is the standard premise of the Hawking-star literature: Caplan, Bellinger et al. 2023 (arXiv:2312.07647), the MIT news summary, and a 2026 follow-up (arXiv:2606.02700, "The Life and Death of Stars That Capture Primordial Black Holes"). The capture-during-collapse mechanism, binding through the time-varying potential of the collapsing cloud, is also prior work. The formal statement here is weaker than that physics. It is a geometric tautology, not a new prediction. Search run: "primordial black hole captured during star formation sinks to core of protostar collapse Hawking star".

**Verdict:** don't keep it.

Sources:
- [arXiv:2312.07647 (html)](https://arxiv.org/html/2312.07647v1)
- [arXiv:2312.07647 (pdf)](https://pdf.arxiv.org/pdf/2312.07647)
- [ar5iv 2312.07647](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [MIT Physics news: what happens to a star that captures a primordial black hole](https://physics.mit.edu/news/what-happens-to-a-star-that-captures-a-primordial-black-hole/)
- [arXiv:2606.02700, The Life and Death of Stars That Capture Primordial Black Holes](https://arxiv.org/pdf/2606.02700)
- [Universe Today](https://www.universetoday.com/articles/what-happens-to-a-star-that-captures-a-primordial-black-hole)
- [Springer s10509-024-04270-1](https://link.springer.com/article/10.1007/s10509-024-04270-1)
