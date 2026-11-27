# A metastable Higgs vacuum needs a non-convex potential, and the expected number of decay bubbles in 10^11 years is at most 10^-500

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-needs-a-non-convex-potential-and-t-try1.lean](052-a-metastable-higgs-vacuum-needs-a-non-convex-potential-and-t-try1.lean)

## Result
Assume the electroweak vacuum is metastable as claimed. Then two things follow.

1. **The potential cannot be convex.** The Standard Model effective potential V, extrapolated to high field values, is not a convex function of the Higgs field. A convex potential cannot have a false vacuum. Metastability therefore forces a barrier: V must bend back down somewhere between our vacuum and the deeper state.
2. **Decay is very unlikely in a cosmological four-volume.** Take a spacetime region of size (10^11 years)^4. This is far larger than our past light cone, since the universe is about 1.4 × 10^10 years old. The expected number of true-vacuum bubbles nucleated in that region, Γ·(10^11)^4, is at most 10^-500.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). It also gives Γ > 0 and a lifetime τ with Γ·τ⁴ = 1 and τ ≥ 10^138.
2. Non-convexity (proof by contradiction): suppose V is convex on ℝ.
   - Our vacuum v is a local minimum, so there is some ε > 0 such that V(v) ≤ V(y) whenever |y − v| < ε.
   - Let d = φ − v and t = ε / (2(|d| + ε)). Then 0 < t < 1, and t·|d| < ε/2 < ε. So the point y = v + t·d = (1−t)·v + t·φ lies inside that ε-ball.
   - Convexity gives V(y) ≤ (1−t)V(v) + tV(φ). Because t > 0 and V(φ) < V(v), the right-hand side is strictly less than V(v).
   - That contradicts V(v) ≤ V(y), so V is not convex.
3. Bubble count:
   - From τ ≥ 10^138 we get τ⁴ ≥ (10^138)^4 = 10^552.
   - Also (10^11)^4 · 10^500 = 10^544 ≤ 10^552.
   - Because Γ ≥ 0, multiplying through gives Γ·(10^11)^4·10^500 ≤ Γ·τ⁴ = 1.

## Why the hypothesis is needed
Take a world where V is constant (V ≡ 0), Γ = 0, and the wall speed is 0. Every World axiom holds:
- A constant function has a local minimum at every point.
- Our vacuum is a global minimum, so Γ = 0 is required.
- A wall speed of 0 is subluminal.

But a constant function is convex, so the first part of the Result fails. Non-convexity comes only from the claimed lower vacuum. Classical local stability alone does not give it.

```lean
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 500 ≤ 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Result says two things: V is not convex on ℝ, and Γ·(10¹¹)⁴·10⁵⁰⁰ ≤ 1. The second is the same as saying Γ·(10¹¹)⁴ ≤ 10⁻⁵⁰⁰. The English headline says exactly this: "a non-convex potential" and "at most 10⁻⁵⁰⁰ bubbles in (10¹¹ yr)⁴". The prose also says that "V must bend back down" between the two vacua. That is a mild overstatement, since the Result only says V is not convex, but it is still a fair reading. I accept the match.
- **From the wild part: no.** Neither part needs the physics.
  - **Part 1** is a textbook fact: for a convex function, every local minimum is a global minimum. Here the World axioms already make v a local minimum (`v_localMin`, a modelling assumption). The hypothesis only adds "some φ has V(φ) < V(v)", which says v is not the global minimum. Put those together and you get non-convexity in one line of pure math. Saying "a false vacuum exists" is close to the definition of a non-convex potential, so this part restates the definition.
  - **Part 2** is arithmetic that weakens the hypothesis. The hypothesis gives Γτ⁴ = 1 and τ ≥ 10¹³⁸, so Γ ≤ 10⁻⁵⁵². Then (10¹¹)⁴·10⁵⁰⁰ = 10⁵⁴⁴ ≤ 10⁵⁵², and the bound follows. This is the stated lifetime bound with 8 orders of magnitude thrown away. It uses no tunnelling physics and does not use the claim that the wall speed tends to 1.
  - **The "why the hypothesis is needed" section** only shows that the conclusion is not automatic without the hypothesis. It does not show that the Result depends on anything physically new.
- **Novelty: known.** That convex functions have no local-but-not-global minima is standard convex analysis. The point that a lifetime of about 10¹³⁹ yr makes decay within cosmological time negligible is the main message of Andreassen–Frost–Schwartz. The paper also gives a 95% confidence lower bound on the lifetime; one version of the search results said more than 10⁵⁸ years and another said 10⁶⁵, and I couldn't check which is right. Either way, nothing new comes out of the Lean statement. Search used: "Andreassen Frost Schwartz scale invariant instantons electroweak vacuum lifetime 10^139…".
- **Verdict:** not worth keeping. It is a definitional consequence plus a weakened numerical restatement of the hypothesis.

Sources:
- [arXiv:1707.08124 (v1)](https://arxiv.org/abs/1707.08124v1)
- [arXiv:1707.08124 (v2)](https://arxiv.org/abs/1707.08124v2)
- [ar5iv HTML](https://ar5iv.arxiv.org/html/1707.08124)
- [INSPIRE copy](https://inspirehep.net/files/8e3cc76a81085ebf42d4f4d5868a4951)
