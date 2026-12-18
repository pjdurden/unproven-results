# One-bit ceiling: under IIT a single binary element has at most log 2 of experience, and a self-copying bit has exactly log 2

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [096-one-bit-ceiling-under-iit-a-single-binary-element-has-at-mos-try2.lean](096-one-bit-ceiling-under-iit-a-single-binary-element-has-at-mos-try2.lean)

## Result
In every world where the hypothesis holds:

1. **Ceiling.** Take any system made of one binary element whose integrated information is nonzero. The quantity of its experience is greater than 0 and at most log 2 nats (one bit). This holds for every stochastic mechanism the element could have and for every current state.
2. **The ceiling is reached.** Any system that is the self-copying bit (currently ON) has exactly log 2 nats of experience. The hypothesis only says the quantity equals Φ, and the file only shows Φ ≥ log 2. The Result pins down the exact value.

So under IIT, the size of a one-element system caps how much experience it can have, whatever its dynamics. The deterministic self-loop sits exactly at that cap.

## How it follows from the hypothesis
1. `key`: suppose 0 ≤ a ≤ 1 and q ≥ a/2. Then a·log(a/q) ≤ log 2.
   - If a = 0, the term is 0.
   - Otherwise 0 < a/q ≤ 2, so log(a/q) ≤ log 2.
   - If the log is nonnegative, multiplying by a ≤ 1 keeps the term at most log 2.
   - If the log is negative, the term is at most 0.
2. `cut_one`: a one-element system has only one admissible cut, M = univ. This cut replaces the mechanism with its average over the two input states, (p(ON) + p(OFF))/2.
3. `eff_le`: compare the intact effect repertoire P with the cut one, Q. At every next state x, P(x) lies in [0,1]. Also Q(x) ≥ P(x)/2, because the cut mechanism averages the actual input with the one other input. This holds for both the ON and OFF outcomes. By step 1, the effect intrinsic difference is at most log 2.
4. `bigPhi_le_cut` and `bigPhi_le_of_one`: Φ is at most φ of the single admissible cut, and φ is at most the effect loss. So every one-element system has Φ ≤ log 2, whatever its mechanism or state.
5. `main`, part 1: if Φ > 0, the hypothesis sets the quantity equal to Φ. So the quantity is positive and, by step 4, at most log 2.
6. `main`, part 2: for the self-loop, `bigPhi_self` gives Φ ≥ log 2 and step 4 gives Φ ≤ log 2, so Φ = log 2. Since Φ > 0, the hypothesis makes the quantity exactly log 2.

## Why the hypothesis is needed
In the model, the quantity of experience is a free phenomenal field. Without the hypothesis it can take any value. The world `wNo` is a valid World: every system is the self-loop, none has experience, and every quantity is 0. In that world part 2 fails, because 0 ≠ log 2. Only the identification "quantity = Φ" carries the causal-structure bound from step 4 over to experience.

```lean
def Result (w : World) : Prop :=
  (∀ i : ℕ, (w.sys i).n = 1 → 0 < bigPhi (w.sys i) →
      0 < w.quantity i ∧ w.quantity i ≤ Real.log 2) ∧
  (∀ i : ℕ, w.sys i = selfSys → w.quantity i = Real.log 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
**Match.** The detailed English points 1 and 2 track `Result` faithfully. The headline does not. It says "a single binary element has at most log 2 of experience", but `Result` caps the quantity only when Φ > 0. A one-element system with Φ = 0 can have any quantity, including 10⁶, and `Result` still holds. Part 2 is stated without the Φ > 0 premise, which is fine because Φ(selfSys) ≥ log 2 is proven. The headline is still a stronger claim than the formal statement, so I'm marking MATCH as NO. If the headline were fixed, the match would be acceptable.

**From the wild part.** The proof does all its work on the made-up Φ, then uses the hypothesis once at the end: quantity = Φ. The steps are:
- `key`: for 0 ≤ a ≤ 1 and q ≥ a/2, a·log(a/q) ≤ log 2. This is elementary real analysis.
- The single admissible cut halves the mechanism.
- The bound Φ ≤ log 2 follows for every one-element system.

All of that is mathematics about the file's own simplified definitions. The cut used is "uniform noise over 2^|M| inputs", with ID = max P·log(P/Q) and P ≤ 1. The hypothesis only copies the number into a free field called `quantity`, so its role is decorative. The physical claim that "consciousness is integrated information" adds nothing beyond relabelling Φ as experience. The `wNo` argument only shows that free fields are free. That is true of any identification hypothesis and doesn't make the result depend on the wild part.

**Physics value.** The log 2 ceiling comes from this toy Φ, not from IIT 4.0. Real IIT 4.0 uses a different measure. It has the selectivity × informativeness intrinsic difference, unit-level φ_s with maximal-state selection, the exclusion postulate, and Φ as a sum over distinctions and relations. In IIT 4.0 a "monad" (a single unit with a self-loop) is the minimal conscious system, and its Φ value depends on those definitions. So "IIT caps a single bit at one bit of experience" is not established for IIT itself. It also isn't surprising: one binary element trivially carries at most one bit of anything. Not worth keeping.

**Novelty.** I ran one search: "IIT 4.0 single unit self-loop maximum phi bound one bit intrinsic difference". It turned up the IIT 4.0 paper and discussion of the monad as the simplest conscious system, but no explicit log 2 ceiling for a single unit. The idea is close to folklore, but I found no source stating it, so NOT FOUND.

Sources:
- [IIT 4.0 (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
- [Minimal IIT model / monad (arXiv 2309.13826)](https://arxiv.org/pdf/2309.13826)
- [Entropy 28(4):410 (single-unit COPY example)](https://www.mdpi.com/1099-4300/28/4/410)
- [PMC 10581496](https://pmc.ncbi.nlm.nih.gov/articles/10581496)
- [arXiv 2510.03881](https://arxiv.org/html/2510.03881v1)
