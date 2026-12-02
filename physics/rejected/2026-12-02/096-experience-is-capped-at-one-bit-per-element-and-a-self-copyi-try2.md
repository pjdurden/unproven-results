# Experience is capped at one bit per element, and a self-copying bit has exactly one bit

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [096-experience-is-capped-at-one-bit-per-element-and-a-self-copyi-try2.lean](096-experience-is-capped-at-one-bit-per-element-and-a-self-copyi-try2.lean)

## Result

In any world where the hypothesis holds, two things are true.

1. **The cap.** Take any system of `n` binary elements with Φ > 0. It has experience, the amount is positive, and the amount is at most `n · log 2` nats (`n` bits). This holds for any mechanisms: stochastic or deterministic, wired any way at all.
2. **The cap is reached.** Every copy of the one-element self-copying memory has exactly `log 2` of experience, which is one bit.

This is surprising for two reasons.

- A system of `n` elements has `2^n` global states and many possible cuts. Even so, the experience it can have grows at most linearly with its size.
- Strengthening a mechanism does not help. Making it more deterministic, or giving it more inputs, cannot push one element past one bit.

## How it follows from the hypothesis

1. **`sum_two`.** Cut a single source element `j`. In the average that defines `cutMech`, only two states pass the filter: the actual state `s`, and `s` with bit `j` flipped. So each target's cut mechanism is `(p(s) + p(s'))/2`.
2. **`sum_bounds`, `cut_bounds`.** Because `0 ≤ p ≤ 1`, the cut probability of turning ON is at least half the intact one. The same holds for turning OFF. Elements that are not targets keep their mechanism unchanged.
3. **`prod_mono_real`, `effect_ratio`.** The effect repertoire is a product of these per-element factors. Multiplying the factor bounds over the `n` elements gives `Q(y) ≥ P(y)/2^n` for every next state `y`.
4. **`term_le`.** Suppose `0 ≤ P ≤ 1` and `Q ≥ P/2^n`. If `P = 0` the term is 0. Otherwise `Q > 0`, `P/Q ≤ 2^n`, and so `P·log(P/Q) ≤ n·log 2`.
5. **`idiff_le`, `bigPhi_le`.** By step 4, the effect loss of the cut `{j}` is at most `n log 2`. For that cut, φ is a minimum, so it is at most the effect loss. Φ is the infimum over cuts, so it is at most that φ.
   - The cut `{j}` is always allowed. If `n = 1`, the self-loop clause permits it. If `n ≥ 2`, element 1 lies in the complement.
   - If `n = 0` there are no cuts, so Φ = 0.
6. **`main`, first part.** If Φ > 0, the hypothesis says the system is conscious and its quantity equals Φ. So the quantity is positive and at most `n log 2`.
7. **`main`, second part.** The self-loop has Φ > 0. The given file proves Φ ≥ log 2, and step 5 with `n = 1` gives Φ ≤ log 2. The hypothesis sets quantity = Φ, so the quantity is exactly `log 2`.

## Why the hypothesis is needed

Without the hypothesis, a world's phenomenal fields are free. In the world `wBig`, every system is the self-copying bit, has experience, and has quantity 5. Since `log 2 < 5`, the claim "quantity = log 2" is false there, so Result fails. The bound on Φ in step 5 holds without the hypothesis, but it is only a fact about Φ. The hypothesis says the quantity of experience equals Φ, and that is the only thing that carries the bound over to experience.

```lean
open Classical

/-- In every system with nonzero integrated information there is experience, of positive
amount and at most one bit (log 2 nats) per binary element; and a one-bit self-copying
memory has exactly one bit of experience. -/
def Result (w : World) : Prop :=
  (∀ i : ℕ, 0 < bigPhi (w.sys i) →
      w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ ((w.sys i).n : ℝ) * Real.log 2) ∧
  (∀ i : ℕ, w.sys i = selfSys → w.quantity i = Real.log 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: don't keep it.**

**1. MATCH.** Result says three things about any system with Φ > 0: it is conscious, its quantity is above 0, and its quantity is at most n·log 2. It also says any system equal to `selfSys` has quantity exactly log 2. The English says the same, so the match is fine. The "surprising" commentary is spin, not extra formal content. One caveat: "a self-copying bit has exactly one bit" only covers this exact `selfSys`, which is ON and has a deterministic copy mechanism. It does not cover systems that are merely isomorphic to it.

**2. FROM_WILD: NO.** All the real work happens in the model, not in the hypothesis.
- The inequality Φ ≤ n·log 2 is plain maths about how this file defines Φ. The cut `{j}` is always allowed, and noising one input at most halves each element's probability factor. That gives Q ≥ P/2ⁿ, and the intrinsic difference is then at most n·log 2. The English itself admits "the bound on Φ holds without the hypothesis".
- The exact value Φ(selfSys) = log 2 is also pure computation. The given file already proves Φ ≥ log 2.
- The hypothesis enters only through the clause `quantity = bigPhi`. That just renames Φ as "experience". Result is therefore a bound on Φ with that relabelling applied, so the hypothesis does decorative work.
- The `wBig` argument only shows that the phenomenal fields are free variables. It does not show any real dependence on the wild claim (intrinsic causal structure).
- The "linear, not 2ⁿ" surprise comes from the simplification. It uses a system-level, single-cut, max-of-single-state intrinsic difference. In real IIT 4.0, the quantity of experience is a whole cause–effect structure (Φ summed over distinctions and relations), and that is not capped linearly.

**3. NOVELTY: KNOWN.** Bounds like this are already in the literature:
- Zaeemzadeh & Tononi, "Upper bounds for integrated information" (PLOS Comp Biol 2024), bounds φ by purview size in bits. That is the same log-of-state-count bound, with the intrinsic difference capped by the number of units.
- The same literature also says the opposite of the "experience grows at most linearly" story. Structure-level Φ bounds grow super- or hyper-exponentially with the number of units (arXiv 2610.02219). So the headline "experience is capped at n bits" is an artifact of the toy definition, not a consequence of IIT.

Search: "upper bounds for integrated information Zaeemzadeh Tononi".

Sources:
- [Zaeemzadeh & Tononi, arXiv 2305.09826](https://arxiv.org/abs/2305.09826v2)
- [PMC full text](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11326638/)
- [arXiv 2610.02219 (arbitrarily large integrated information)](https://arxiv.org/pdf/2610.02219)
- [IIT, Wikipedia](https://en.wikipedia.org/wiki/Integrated_information_theory)
