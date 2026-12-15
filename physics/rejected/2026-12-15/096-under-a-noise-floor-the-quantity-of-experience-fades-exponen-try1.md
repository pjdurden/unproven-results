# Under a noise floor, the quantity of experience fades exponentially with system size

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [096-under-a-noise-floor-the-quantity-of-experience-fades-exponen-try1.lean](096-under-a-noise-floor-the-quantity-of-experience-fades-exponen-try1.lean)

## Result

Suppose every element of a system is at least slightly noisy: whatever the present state, each element turns ON with probability between δ and 1 − δ, where 0 < δ ≤ 1/2. Call δ the noise floor. For any such system with n elements and nonzero integrated information:

1. It has experience, and the quantity of that experience is strictly positive but at most (1 − δ)^n · log((1 − δ)/δ).
2. For every threshold q > 0 there is a size N, fixed by δ and q, such that no such system with more than N elements has experience of quantity q or more.

So at a fixed noise level, making a system larger does not let its experience grow without limit. The cap shrinks exponentially with the number of elements, however the elements are wired. With 1 percent noise and 1000 elements, the cap is about 0.0002 nats. A large system with a substantial quantity of experience must contain an element that is nearly deterministic for some input.

Quantity here is the simplified system-level Φ of the frozen statement, not the full IIT 4.0 measure.

## How it follows from the hypothesis

1. **A count.** Exactly 2^|M| global states agree with a given state outside the source set M (`count_agree`). The cut mechanism is therefore a true average of the original one.
2. **Noise survives cutting.** An average of numbers in [δ, 1 − δ] stays in [δ, 1 − δ], so every cut mechanism obeys the same noise floor (`avg_bd`, `cutMech_bd`).
3. **A cut that disturbs one element.** For any element i there is an allowed cut that leaves every other mechanism unchanged (`exists_cut`). Its sources are all elements except i, or i itself when n = 1.
4. **The loss under that cut.** In the effect repertoire, all factors except the i-th cancel in the ratio P/Q. What remains is at most (1 − δ)/δ. The weight P(y) in front of the logarithm is a product of n factors, each at most 1 − δ, so it is at most (1 − δ)^n (`prod_le_pow_size`, `prod_loss`).
5. **Bound on Φ.** Φ is a minimum over cuts and over the cause and effect sides, so it is at most this one effect loss (`bigPhi_le`).
6. **The wild step.** The hypothesis says a system with Φ > 0 has experience whose quantity equals Φ. The bound on a causal quantity becomes a bound on experience.
7. **The size limit.** Since (1 − δ)^N tends to 0, some N pushes the cap below q. Any larger system stays below q as well (`main`, second part).

## Why the hypothesis is needed

Steps 1 to 5 concern only Φ. Without the hypothesis, nothing connects Φ to whether a system has experience or how much.

The theorem `needs` gives a world made of copies of one noisy element, which keeps its state with probability 3/4. Its noise floor is 1/4 and its Φ is proved positive, so the Result applies to it. In that world the quantity of experience is declared to be 100, while the cap is (3/4) · log 3, which is below 2. The Result fails there. The same example shows that the conditions in the Result can be met.

```lean
/-- Every element keeps at least `δ` of noise: whatever the present state, it turns ON
with probability between `δ` and `1 - δ`. -/
def NoiseFloor (δ : ℝ) (S : PhysSystem) : Prop :=
  ∀ (i : Fin S.n) (x : St S.n), δ ≤ S.mech i x ∧ S.mech i x ≤ 1 - δ

/-- With noise floor `δ`, integrated systems have experience whose quantity is positive
but exponentially small in the number of elements. Hence, for each threshold `q`, there
is a size beyond which no such system has experience of quantity `q` or more. -/
def Result (w : World) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    (∀ i : ℕ, NoiseFloor δ (w.sys i) → 0 < bigPhi (w.sys i) →
      w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ (1 - δ) ^ (w.sys i).n * Real.log ((1 - δ) / δ)) ∧
    (∀ q : ℝ, 0 < q → ∃ N : ℕ, ∀ i : ℕ,
      NoiseFloor δ (w.sys i) → 0 < bigPhi (w.sys i) →
      q ≤ w.quantity i → (w.sys i).n ≤ N)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Recommendation:** not worth keeping as a consequence of the wild hypothesis. At most, keep it as a small standalone lemma about this simplified Φ.

**MATCH**
- The two numbered claims are the two conjuncts of `Result`: conscious, with 0 < quantity ≤ (1−δ)^n·log((1−δ)/δ), and a size N that depends on δ and q.
- Lean lets N depend on the world as well. The English says N is "fixed by δ and q", which is slightly stronger than the literal statement. It is harmless, because the first conjunct gives a world-independent N.
- The numerical example is right: 0.99^1000 · ln 99 ≈ 4.3e-5 × 4.6 ≈ 2.0e-4.
- The "nearly deterministic element" remark is a loose contrapositive of the second conjunct. It holds if "nearly deterministic" means some ON probability lies outside [δ, 1−δ].
- The English says openly that Φ is the simplified version, not full IIT 4.0.

**FROM_WILD**
- All the content is the theorem "noise floor δ implies Φ ≤ (1−δ)^n·log((1−δ)/δ)". By the write-up's own account, steps 1–5 "concern only Φ". It is elementary probability about a defined function and holds whether or not IIT is true.
- The hypothesis enters only at step 6, as the substitution quantity := Φ, with "conscious" copied over from the hypothesis's conclusion. Any bound on Φ could be relabelled as a bound on experience this way.
- The quality and causal-isomorphism clause is never used.
- `needs` shows only that a free field can be set to 100 when nothing constrains it. That proves logical dependence on the identification, not that the wild claim does any work.
- The decay also comes from a modelling choice. The intrinsic difference multiplies the log-ratio by P(x), the probability of a full n-element state. With independent noisy elements that weight is at most (1−δ)^n. One cut that disturbs a single element then keeps the log factor bounded. A loss measure without that weight need not decay this way; KL divergence, for example, sums over states.

**NOVELTY**

I found no source stating this exponential bound, or its reading as a size limit on experience. The ingredients are known, so it looks like a short corollary rather than a surprise. Closest prior work:
- **Upper bounds for integrated information** (https://arxiv.org/html/2305.09826v2): says "Adding new units can never increase the selectivity" and that large φ needs selectivity close to 1. Search excerpts also say large systems with high indeterminism break down into many small complexes with low Φ. I found no noise-floor bound that decays with n, but the last ~41,000 characters of the page were not read.
- **IIT 4.0** (https://arxiv.org/pdf/2212.14787): search excerpts say that adding units can raise informativeness while diluting selectivity. This is the same mechanism, stated qualitatively.
- **Intrinsic cause-effect power: the tradeoff between differentiation and specification** (https://arxiv.org/html/2510.03881v1): the optimal state probability falls with system size, yet intrinsic information rises. The setup differs and has no fixed noise floor.
- **Integrated information in the thermodynamic limit** (https://arxiv.org/abs/1806.07879): integration diverges at certain critical points in kinetic Ising models. It uses different measures, which suggests the decay depends on the measure chosen.
- **System integrated information, Marshall et al.** (https://arxiv.org/pdf/2212.14537): covers how determinism, degeneracy and fault lines affect φ_s. The PDF text could not be extracted, so I know it only from search excerpts and cannot rule out a related remark there.
- **A Neuronal Noise Critique of Integrated Information Theory** (https://arxiv.org/pdf/2112.03151): search excerpts say noise reduces integration. No size law appeared in them.

Searches covered:
- upper bounds on Φ under noise, and exponential decrease with system size
- IIT 4.0 selectivity dilution and determinism
- Φ vanishing for large noisy systems, and the thermodynamic limit
- φ_s for indeterministic units and macro units
