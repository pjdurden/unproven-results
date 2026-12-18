# Real-time computable irrationals stay irrational under algebraic shifts and powers

- Hypothesis: #91 Hartmanis-Stearns conjecture ([file](../../hypotheses/091-hartmanis-stearns-conjecture.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [091-real-time-computable-irrationals-stay-irrational-under-algeb-try1.lean](091-real-time-computable-irrationals-stay-irrational-under-algeb-try1.lean)

## Result
Take a base b ≥ 2 and a real number x whose base-b digits a multi-stack machine can print in real time. If x is irrational, then x^n + y is irrational for every n ≥ 1 and every real algebraic number y. For example, x + √2, x² - ∛5 and x^7 + 1/3 are all irrational.

## How it follows from the hypothesis
1. Apply the hypothesis to x. Either x equals a rational q, which contradicts the assumption that x is irrational, or x is transcendental over ℚ.
2. Suppose x^n + y = q for some rational q. Then x^n = q - y.
3. A rational number is algebraic, and the difference of two algebraic numbers is algebraic. So x^n is algebraic.
4. Since n > 0, x^n being algebraic makes x algebraic. Equivalently, a positive power of a transcendental number is transcendental. This contradicts step 1, so x^n + y is irrational.

## Why the hypothesis is needed
The Result implies the hypothesis back (`reverse` below). Take x real-time computable and irrational, and suppose x were algebraic. Set y = -x and n = 1. The Result then says x + (-x) = 0 is irrational, which is false. So proving the Result outright would settle the Hartmanis–Stearns conjecture, which is open.

```lean
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x → Irrational x →
    ∀ y : ℝ, IsAlgebraic ℚ y → ∀ n : ℕ, 0 < n → Irrational (x ^ n + y)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says exactly what `Result` says. The base is b ≥ 2, x is a real-time computable real (multi-stack machine, Mathlib's `TM2`), x is irrational, y is a real algebraic number (`IsAlgebraic ℚ y`), and n ≥ 1. The conclusion is that xⁿ + y is irrational. The examples x + √2, x² − ∛5 and x⁷ + 1/3 are all instances.
- **Not from the wild part. The Result is the hypothesis restated.** The submission's own `reverse` shows this: taking n = 1 and y = −x turns `Result` back into "no real-time computable irrational is algebraic", which is the Hartmanis–Stearns conjecture. Going forward, the only step after applying the hypothesis is textbook field theory: algebraic numbers form a field, and if xⁿ is algebraic with n > 0 then x is algebraic. No consequence of real-time computability is used beyond what the hypothesis states. Changing x to xⁿ + y with algebraic y is decoration around "x is transcendental". This is the "restatement / trivially instantiated" case, so NO. The stated "Why wild" consequence (no O(n) integer multiplication) plays no role here.
- **Side remark on the model.** One-step-per-digit `TM2` with finitely many stacks can simulate real-time multitape Turing machines, since each tape is two stacks. So the Lean hypothesis matches the open conjecture. The "multistack machines" in Adamczewski–Cassaigne–Le Gonidec, for which they say the problem is "solved in a satisfactory way", must be a weaker model than this, though I did not check their definition. Their proven result covers deterministic pushdown automata, so the hypothesis is not trivialised.
- **Known.** The conjecture is standardly phrased as "no irrational algebraic number is real-time computable". The fact that transcendence survives algebraic shifts and positive powers is folklore. This combination is an immediate corollary and adds nothing new. Search: "Hartmanis-Stearns conjecture real-time computable irrational transcendental corollary algebraic". Sources:
  - [Wikipedia: Hartmanis–Stearns conjecture](https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture)
  - [arXiv 1601.02771 (Adamczewski–Cassaigne–Le Gonidec)](https://arxiv.org/abs/1601.02771)
  - [arXiv 1803.10267](https://arxiv.org/abs/1803.10267v1)
  - [arXiv 1805.02572](https://arxiv.org/pdf/1805.02572)
