# A metastable Higgs vacuum forces a non-convex effective potential

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean)

## Result
In any world where the hypothesis holds, the Standard-Model effective Higgs potential `V` is not a convex function of the field. Physically, the potential has a barrier, so no convex approximation of it is accurate globally. This matters because effective potentials are often treated as convex: the Legendre-transform definition of the effective action is always convex, and so are many truncations of it. Any such description cannot represent a metastable electroweak vacuum.

## How it follows from the hypothesis
1. The first part of the hypothesis gives a field value `φ` with `V φ < V v`: a lower-energy state exists.
2. The model assumes that `v` is a local minimum of `V`.
3. Suppose `V` were convex on all of ℝ. Then Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ` turns the local minimum at `v` into a global one: `V v ≤ V x` for every `x`.
4. Taking `x = φ` gives `V v ≤ V φ`, which contradicts step 1. So `V` is not convex.

## Why the hypothesis is needed
The structure alone allows a stable vacuum. Take `V φ = (φ - 1)^2` with `v = 1`, `Γ = 0` and the same subluminal wall profile used in the frozen file. This satisfies every field of `World`, and `V` is convex there, so `Result` fails. Convexity only breaks once there is a deeper state, and that state is exactly what the metastability claim supplies.

```lean
/-- The effective Higgs potential is not a convex function of the field value. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** `Result` says only `¬ ConvexOn ℝ Set.univ w.V`. The English claims more than that. (a) It says "the potential has a barrier". Non-convexity does not imply a barrier, and the proof never builds one. (b) It says "no convex approximation of it is accurate globally". That is a claim about approximations, and nothing about approximations is formalised. (c) It says "any such description [Legendre-transform effective action, truncations] cannot represent a metastable electroweak vacuum". This is a physics claim about other objects, outside the `World` structure. The headline sentence ("metastability forces a non-convex potential") is a fair reading. The surrounding claims are not.
- **FROM_WILD:** The proof uses one fact from mathematics: for a convex function, a local minimum is also a global minimum (`IsMinOn.of_isLocalMin_of_convex_univ`). It needs two inputs. One is the local minimum at `v`, which comes from the modelling assumption `v_localMin`. The other is the first conjunct of the hypothesis, `∃ φ, V φ < V v`. That conjunct just says "there is a lower state", which is the definition of a false vacuum. None of the wild parts are used: Γ > 0 (decay actually happens), the wall approaching light speed, and the lifetime of about 10^139 years. The result is a basic consequence of the definition of metastability and is unrelated to the 2017 calculation. The "why the hypothesis is needed" counterexample only shows that conjunct 1 is needed. It does not show that the claimed physics is involved.
- **NOVELTY:** This is textbook material. It has long been known that a potential with more than one minimum, or a false vacuum, is non-convex. So is the tension with the effective potential defined by a Legendre transform, which is always convex: that is the Fujimoto–O'Raifeartaigh–Parravicini / Weinberg–Wu "convexity problem". Weinberg and Wu read the non-convex perturbative potential as describing a decaying state. Later work connects tunnelling rates to a non-convex false-vacuum effective action. Search used: "effective potential convexity metastable vacuum Legendre transform non-convex Weinberg Wu". One caveat: the SM instability is a non-convexity at large field values, beyond the electroweak minimum, not between two minima (0802.4423). That does not make the result new.
- **Verdict:** Not worth keeping. It is a definitional consequence plus one Mathlib lemma, wrapped in physics wording that claims more than the result shows.

Sources:
- [Einhorn review, hep-ph/0702295](https://arxiv.org/pdf/hep-ph/0702295v1)
- [Convexity, gauge-dependence and tunneling rates, arXiv:1510.07613](https://arxiv.org/pdf/1510.07613)
- [Effective potential and vacuum stability, arXiv:0802.4423](https://arxiv.org/pdf/0802.4423)
- [Nonperturbative fluctuations and metastability, arXiv:1507.02498](https://arxiv.org/pdf/1507.02498)
- [Cosmic phase transitions review, arXiv:1811.01948](https://arxiv.org/pdf/1811.01948)
