# Under IIT, no single binary element can have more than one bit of experience, and the self-copying bit has exactly one bit

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [096-under-iit-no-single-binary-element-can-have-more-than-one-bi-try2.lean](096-under-iit-no-single-binary-element-can-have-more-than-one-bi-try2.lean)

## Result
Take any world that obeys the hypothesis, and any system in it made of exactly one binary element. Its mechanism can be any stochastic rule, deterministic or noisy, and its current state can be either value. If its integrated information is positive, the quantity of its experience is at most log 2, which is one bit. The bound is sharp. Every copy of the self-copying bit has an experience of exactly log 2, no more and no less.

So IIT puts a hard ceiling on how much a single element can feel. No choice of mechanism can push it past one bit, and the simplest memory loop already reaches that ceiling.

## How it follows from the hypothesis
1. **A pointwise bound (`half_bound`).** Suppose 0 ≤ u ≤ 1 and q ≥ u/2. Then u · log(u/q) ≤ log 2. If u = 0 the left side is 0. Otherwise q > 0, so u/q ≤ 2, which gives log(u/q) ≤ log 2. Multiplying by u ≤ 1 finishes the bound.
2. **The cut mechanism of any one-element system (`cut_one`).** In a one-element system the only admissible cut has sources M = {0}, and it severs the self-loop. The cut mechanism is the average (p(ON) + p(OFF))/2, whatever the current input is.
3. **The effect loss is at most log 2 (`eff_le_log2`).** For a next state y, the intact effect repertoire is either p(s) or 1 − p(s). The cut repertoire is the matching average. Because the current state s is one of the two averaged states, and every probability lies in [0,1], the cut value is always at least half the intact value. This holds on the ON branch and on the OFF branch. Step 1 then bounds every term of the intrinsic difference, so it bounds their supremum too.
4. **Φ ≤ log 2 for every one-element system (`bigPhi_le_log2`).** Φ is an infimum over cuts, so it is at most the loss of the one admissible cut. That loss is a minimum of the cause loss and the effect loss, so it is at most the effect loss. Step 3 bounds that by log 2.
5. **Using the hypothesis (`main`).** When Φ > 0, the hypothesis sets quantity = Φ. Step 4 then gives quantity ≤ log 2. For the self-copying bit, the frozen file shows Φ > 0 and Φ ≥ log 2. Together with step 4 this gives Φ = log 2, so the quantity is exactly log 2.

## Why the hypothesis is needed
The facts about experience are free fields of a world. In the world `wNo`, every system is the self-copying bit, yet every quantity is 0. That world breaks the exact-one-bit clause, because log 2 > 0. The ceiling also depends on the hypothesis: nothing else stops a world from giving a one-element system with Φ > 0 a quantity of 5. Only the identity quantity = Φ, together with the general bound Φ ≤ log 2 for every one-element mechanism, carries the cap over from causal structure to experience.

```lean
/-- Under any world: every one-element system with positive integrated information
has experience of quantity at most `log 2` (one bit), and every copy of the
self-copying bit has experience of exactly `log 2`. -/
def Result (w : World) : Prop :=
  (∀ i : ℕ, (w.sys i).n = 1 → 0 < bigPhi (w.sys i) → w.quantity i ≤ Real.log 2) ∧
  (∀ i : ℕ, w.sys i = selfSys → w.quantity i = Real.log 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The body of the English text matches Result. It covers one-element systems with Φ > 0, a ceiling of quantity ≤ log 2 (log 2 nats is one bit), and quantity exactly log 2 when `w.sys i = selfSys`. Two small overreaches:
  - The headline says "no single binary element can have more than one bit." Read loosely, that covers an element inside a larger system. Result only covers whole systems with n = 1. The body says this correctly.
  - "Every copy of the self-copying bit" suggests causal isomorphism, but Result uses literal equality to `selfSys`. It makes no difference in practice.
  
  I accept the match, with the headline flagged.
- **FROM_WILD.** All the real content is a fact about the toy definition, Φ ≤ log 2 for every one-element system. It follows from the cut averaging over two states, from intrinsic difference being bounded by log(P/Q) ≤ log 2, and from min and inf being at most any single term. None of that uses the hypothesis. The hypothesis only supplies the substitution quantity = Φ. That is an instance of the claim, not a use of its wild part (that integrated information *is* experience). The world `wNo` only shows that the phenomenal fields are free. It doesn't show the result depends on anything beyond a definitional relabelling. The ceiling is also partly an artefact of modelling choices: the simplified system-level Φ, the forced self-loop cut when n = 1, and the max-type intrinsic difference with P ≤ 1. Real IIT 4.0 usually treats a single unit differently, for example by excluding self-loop-only systems. Verdict: a trivial corollary of a lemma about the model. Not worth keeping.
- **NOVELTY.** I found no source stating this exact bound for a one-element system. The closest related work is Zaeemzadeh & Tononi, "Upper bounds for integrated information" (arXiv:2305.09826). It derives upper bounds on φ for distinctions of fixed size, in the same spirit, and probably covers this case in substance. More generally, φ ≤ log |states| is the folklore kind of bound one would expect. Searched: "integrated information Φ upper bound single binary element self-loop one bit IIT 4.0".

Sources:
- [Upper bounds for integrated information (arXiv:2305.09826)](https://arxiv.org/abs/2305.09826v2)
- [IIT 4.0 (arXiv:2212.14787)](https://arxiv.org/pdf/2212.14787)
- [IIT 4.0, PMC](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [Integrated information theory, Wikipedia](https://en.wikipedia.org/wiki/Integrated_information_theory)
