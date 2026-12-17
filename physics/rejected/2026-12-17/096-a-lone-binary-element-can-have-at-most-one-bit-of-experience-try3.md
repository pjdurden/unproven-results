# A lone binary element can have at most one bit of experience, and a self-copying bit has exactly one

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [096-a-lone-binary-element-can-have-at-most-one-bit-of-experience-try3.lean](096-a-lone-binary-element-can-have-at-most-one-bit-of-experience-try3.lean)

## Result
In any world where the hypothesis holds:

1. **Ceiling.** Every one-element system with Φ > 0 has experience. Its quantity is positive and at most log 2 nats, which is one bit.
2. **The ceiling is reached.** Every system that is the single self-copying element (currently ON) has experience of exactly log 2, one bit.

So the hypothesis does not only say that a lone flip-flop is "slightly conscious". It fixes an exact ceiling on how much a single bit can experience, and the simplest memory cell reaches that ceiling.

## How it follows from the hypothesis
1. `cut_univ1`: in a one-element system, the only admissible cut is `M = univ`, which severs the self-loop. After the cut, the mechanism is the constant `(Σ_z p(z))/2`, the input replaced by uniform noise.
2. `tpm1`, `cutTpm`: the cut transition probability into the current state `s` does not depend on the prior state. It equals half the reachability mass `R = Σ_a T(a→s)`, and the hypothesis guarantees `R > 0`.
3. `half_ratio`, `causeCut`: so the cut cause repertoire is uniform. It equals 1/2 on both prior states.
4. `tpm_nonneg`: the intact cause repertoire `P(x) = T(x→s)/R` lies in [0, 1].
5. `term_le`: for 0 ≤ P ≤ 1, `P·log(P/(1/2)) = P·log(2P) ≤ log 2`.
6. `idiff_cause_le`: taking the supremum over states, the cause-side intrinsic difference of that cut is at most log 2.
7. `bigPhi_le_of_one`: Φ is at most the φ of the cut `univ`, which is at most its cause loss. So Φ ≤ log 2 for every one-element system, whatever its mechanism or state.
8. `main`, part 1: the hypothesis gives `conscious i` and `quantity i = Φ`. With Φ > 0 and step 7, this gives 0 < quantity ≤ log 2.
9. `main`, part 2: the existing lemmas `selfLoop_phi_pos` and `bigPhi_self` give Φ(self-loop) > 0 and Φ ≥ log 2. With step 7, Φ = log 2. The hypothesis then turns this into experience with quantity exactly log 2.

## Why the hypothesis is needed
Phenomenal facts are free fields of a World. In the world `wNo`, every system is the self-copying bit, which has Φ = log 2 > 0, yet no system is conscious and every quantity is 0. Part 2 of the Result fails there, so the Result does not hold without the hypothesis.

The proof relies on the identity "quantity = Φ" together with the specific structure of Φ: the self-loop cut, causal marginalisation to uniform noise, and the intrinsic difference. Together these turn an information-theoretic ceiling on Φ into a ceiling on experience. The quality clause is never used.

```lean
open Classical

/-- A single binary element can host at most one bit (log 2 nats) of experience,
whenever it has any; the self-copying bit has exactly one bit of experience. -/
def Result (w : World) : Prop :=
  (∀ i : ℕ, (w.sys i).n = 1 → 0 < bigPhi (w.sys i) →
      w.conscious i ∧ 0 < w.quantity i ∧ w.quantity i ≤ Real.log 2) ∧
  (∀ i : ℕ, w.sys i = selfSys → w.conscious i ∧ w.quantity i = Real.log 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The headline claim, "A lone binary element can have at most one bit of experience", overstates what the Result proves. Part 1 of the Result only bounds the quantity when Φ > 0. A one-element system with Φ = 0 can still have `conscious = True` and `quantity = 10^6` in a world where the Hypothesis holds, because the Hypothesis says nothing about systems with Φ = 0. So the Result does not give a general ceiling on experience for a single bit. The body text says "with Φ > 0" correctly, but the summary sentence ("fixes an exact ceiling on how much a single bit can experience") does not. Part 2 also only covers systems that are literally `selfSys` (the copying element in the ON state), not "a self-copying bit" in general.
- **FROM_WILD.** The real content is a fact about the file's own simplified Φ: Φ ≤ log 2 for every one-element system. The proof is short. There is only one admissible cut, the cut cause repertoire is uniform at 1/2, and P·log(2P) ≤ log 2 when 0 ≤ P ≤ 1. That bound comes from the modelling choices (the intrinsic-difference formula, noise at 1/2, a single cut), not from the claim that consciousness is integrated information. The Hypothesis only supplies `quantity = Φ` to relabel that bound as a bound on experience, so its use is decorative. The `wNo` argument only shows that the phenomenal fields are free, which is true by construction. The bound also probably does not hold in real IIT 4.0. A 2025 analysis argues that a deterministic single-unit COPY system gives no intrinsic difference, which would make its Φ 0, not log 2 ([arXiv 2510.03881](https://arxiv.org/html/2510.03881v1)). So the "exactly one bit" in part 2 may just be an artifact of the toy definition.
- **NOVELTY.** I ran one search: "IIT 4.0 single unit self-loop maximum phi one bit bound". It found no published statement of a one-bit Φ ceiling for single units. Related work: the minimal self-loop system ([arXiv 2309.13826](https://arxiv.org/pdf/2309.13826)), the IIT 4.0 definitions ([arXiv 2212.14787](https://arxiv.org/pdf/2212.14787), [PMC10581496](https://pmc.ncbi.nlm.nih.gov/articles/10581496)), and known hyper-exponential upper bounds on Φ ([arXiv 2610.02219](https://arxiv.org/pdf/2610.02219)). The result is trivial for this toy model, so it not being in the literature doesn't add value.
- **Verdict:** not worth keeping.
