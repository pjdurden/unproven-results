# A self-dependent bit has experience of at most one bit (log 2 nats)

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [096-a-self-dependent-bit-has-experience-of-at-most-one-bit-log-2-try3.lean](096-a-self-dependent-bit-has-experience-of-at-most-one-bit-log-2-try3.lean)

## Result
Take any system made of one binary element whose next-state probability depends on its present state, however weakly or noisily, in any reachable current state. If the hypothesis holds, that system has experience. The quantity of that experience is strictly positive and never more than log 2 nats, which is one bit. No choice of mechanism can push a one-bit system's experience above one bit. The claim does not cover a mechanism that ignores its own state, and the hypothesis says nothing about such systems.

## How it follows from the hypothesis
1. A one-element system has only one admissible cut, the one that severs its self-loop (M = univ). So Φ equals the loss under that cut (`bigPhi_one`).
2. Write a = p(ON | ON) and b = p(ON | OFF). Because the element depends on its state, a ≠ b (`ab_ne`). Both lie in [0,1], so the cut mechanism is the constant m = (a+b)/2, with 0 < m < 1 (`cut1`, `m_pos`, `m_lt`).
3. After the cut, the cause repertoire is uniform: Q(x) = 1/2 for both prior states (`causeQ`, `half_of`).
4. The effect loss is positive. The current ON probability c is either a or b, so c ≠ m. Whichever side of m it falls on, one output state has P > Q > 0. That state alone gives P·log(P/Q) > 0 (`eff_pos`, `pos_term`, `idiff_pos_of`).
5. The cause loss is positive. The two transition weights into the current state differ, so one prior state has a posterior above 1/2 = Q (`cause_pos`).
6. So Φ > 0.
7. Upper bound. With Q = 1/2 and P in [0,1], every term P·log(2P) is at most log 2. So the cause loss is at most log 2, and Φ = min(cause, effect) is at most log 2 (`idiff_le_log2`).
8. Apply the hypothesis. Φ > 0 gives experience, and quantity = Φ carries both bounds from steps 6 and 7 over to the amount of experience (`main`).

## Why the hypothesis is needed
In the world `wNo`, every system is the self-copying bit. Each one depends on its own state, but none has experience, so Result fails there (`needs`). A World leaves the phenomenal facts free. Only the identity "quantity = Φ" turns the bound on Φ into a bound on experience.

```lean
/-- The mechanism of the system depends on the state at all. For `n = 1` this means
the element depends on its own present state. -/
def DependsOnSelf (S : PhysSystem) : Prop :=
  ∃ (k : Fin S.n) (x y : St S.n), S.mech k x ≠ S.mech k y

/-- Every one-bit system whose next state depends on its present state has experience,
of strictly positive quantity, never exceeding one bit (log 2 nats). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, (w.sys i).n = 1 → DependsOnSelf (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i ∧ w.quantity i ≤ Real.log 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English describes `Result` correctly. Both cover a system with n = 1 whose mechanism depends on its state (`DependsOnSelf`), in any reachable state, and both conclude it is conscious with 0 < quantity ≤ log 2. Two remarks in the English go beyond `Result`: "No choice of mechanism can push it above one bit" just restates the ∀ in `Result`, and "the hypothesis says nothing about mechanisms that ignore their state" is commentary, not part of the claim. Neither overclaims. "One bit = log 2 nats" is just a unit conversion.
- **FROM_WILD: NO.**
  - All the real content is a calculation of the file's own simplified Φ for a one-element system. Only one cut is allowed, the cut cause repertoire is uniform, and with Q = 1/2 and P ∈ [0,1] each term P·log(2P) is at most log 2. That is elementary maths about the toy definition, not physics drawn from IIT.
  - The hypothesis does only two things. "Φ > 0 → conscious" is applied to a class of instances, and "quantity = Φ" relabels a bound on Φ as a bound on experience. The second is a definitional identity applied directly. So `Result` is a special case of the hypothesis plus a bound on the model's own formula.
  - The `wNo` argument for "why the hypothesis is needed" only shows that the phenomenal fields are free. It doesn't show that anything deep in the wild claim is doing work.
  - The log 2 ceiling comes from this simplified system-level measure: a min over cause and effect, intrinsic difference against a uniform-noise cut, and an ad hoc rule that in a one-element system the cut severs the self-loop. It is not established for real IIT 4.0, where a lone unit with a self-loop is handled differently and φ_s is normalised differently. So the "one bit of experience at most" claim reflects how this model was built more than it reflects IIT.
- **NOVELTY.** I ran one search ("integrated information single binary element self-loop phi upper bound one bit") and found no source stating this exact bound. Close relatives exist: general upper bounds on integrated information (Zaeemzadeh & Tononi), and the well-known fact that a measure built on intrinsic difference over n binary units is bounded by roughly n·log 2. The result is trivial enough that the lack of a citation means little.
- **Verdict:** not worth keeping. It is a sanity-check computation on a toy Φ, presented as a claim about consciousness.

Sources:
- [Upper bounds for integrated information (arXiv:2305.09826)](https://arxiv.org/abs/2305.09826v2)
- [The Phi measure of integrated information is not well-defined for general physical systems](https://arxiv.org/pdf/1902.04321)
- [Improved Measures of Integrated Information](https://arxiv.org/pdf/1601.02626)
- [A Principled Infotheoretic φ-like Measure](https://arxiv.org/pdf/1401.0978)
