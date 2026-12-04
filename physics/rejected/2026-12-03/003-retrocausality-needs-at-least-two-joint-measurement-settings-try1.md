# Retrocausality needs at least two joint measurement settings

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [003-retrocausality-needs-at-least-two-joint-measurement-settings-try1.lean](003-retrocausality-needs-at-least-two-joint-measurement-settings-try1.lean)

## Result
Take any hidden-state account that agrees with quantum mechanics and has the retrocausal property. The two wings together must then offer at least two distinct setting configurations: `2 ≤ sA * sB`. Put plainly, if the future really influences the hidden state, the experimenters must have a real choice to make. If only one joint configuration of the apparatus is possible, the hidden state cannot depend on future settings in any way. This holds for every quantum state, measurement, response function and distribution of the past.

## How it follows from the hypothesis
1. The hypothesis gives one of two cases. In the first case there are settings `a, a'` on wing A and `b` on wing B for which it is not almost surely true over the past that `hidden a b o = hidden a' b o`. The second case is the same with the roles of A and B swapped.
2. Take the first case. The two A settings must differ. If `a = a'`, the two kernels would be literally the same. They would then agree at every past and so almost surely, which contradicts step 1.
3. Distinct elements of `Fin sA` have distinct values below `sA`, so `sA ≥ 2`. The setting `b` exists, so `sB ≥ 1`.
4. Multiplying gives `sA * sB ≥ 2 * 1 = 2`.
5. The second case is symmetric. There `b ≠ b'` gives `sB ≥ 2` and `a` gives `sA ≥ 1`, so `sA * sB ≥ 1 * 2`.

## Why the hypothesis is needed
Nothing in a `World` forces more than one setting. The world `mk1` below meets every constraint in `World`: a valid causal geometry, a trace-one state, a POVM on each wing, and exact agreement with the Born rule. It has `sA = sB = 1`, so `sA * sB = 1` and `Result` fails. Without retrocausal dependence, an experiment with a single configuration is fully consistent. So the lower bound comes only from the requirement that the hidden state respond to a change in a future setting.

```lean
/-- The experiment offers at least two joint setting configurations. -/
def Result (w : World) : Prop := 2 ≤ w.sA * w.sB
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline (`2 ≤ sA * sB`) matches `Result`. The English goes further in two places:
  - It says the experimenters "must have a real choice to make." `sA * sB` only counts how many setting labels the model has. The model doesn't assume `FreeSettings`, and `choose` can be fully fixed by the past. A world where the past fixes every setting can still satisfy both the hypothesis and the result. So the result says nothing about real or free choice.
  - The "why the hypothesis is needed" section relies on a world `mk1` that isn't given. Only `mkW` with `sA = 2` is defined. The text describes `mk1` but it isn't shown or checked here.
- **FROM_WILD:** The result is trivial. The hypothesis says some kernel changes when one setting index changes. That needs two different indices, so `sA ≥ 2` or `sB ≥ 2`, and the other factor is at least 1 because an index exists. This is the general fact that a function can only "depend on" a variable that takes two or more values. It doesn't use anything about retrocausality: not the order of events in time, not spacelike separation, not `agrees`/Born, and not locality. The same proof would work if `hidden` depended on any argument with any meaning, past settings included. The result follows from how the hypothesis is set up, not from anything physical in it.
- **NOVELTY:** The search turned up Price's paper ([arXiv 1002.0906](https://www.arxiv.org/abs/1002.0906v3), [ar5iv](https://ar5iv.labs.arxiv.org/html/1002.0906), [PhilSci 8879](https://philsci-archive.pitt.edu/8879)) and related work ([arXiv 1307.7744](https://arxiv.org/pdf/1307.7744), [arXiv 1607.07871](https://ar5iv.arxiv.org/html/1607.07871)). None of them states this bound as a separate result. That's because it's built into the idea: "depends on the measurement setting" already assumes the setting can take more than one value, which is standard in every Bell-type setup. I'm marking it KNOWN for that reason; I didn't find it written down anywhere.
- **Verdict:** Don't keep it. It's a restatement of the hypothesis, and the English adds a physics claim ("real choice") that the result doesn't support.
