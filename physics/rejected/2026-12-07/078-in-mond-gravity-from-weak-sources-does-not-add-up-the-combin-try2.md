# In MOND, gravity from weak sources does not add up: the combined pull approaches a fixed fraction √(x+y)/(√x+√y) of the summed pulls

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [078-in-mond-gravity-from-weak-sources-does-not-add-up-the-combin-try2.lean](078-in-mond-gravity-from-weak-sources-does-not-add-up-the-combin-try2.lean)

## Result
Take two sources whose Newtonian accelerations at a test point point the same way and are in the fixed ratio x : y. Scale both by a common factor s, so the Newtonian fields are s·x and s·y. As s → 0⁺ (the weak-field limit), the true acceleration from both sources together, divided by the sum of the true accelerations each source would give alone, tends to

  √(x+y) / (√x + √y).

This number is always strictly below 1 and gets as low as 1/√2 when the sources are equal. In weak fields the dynamics breaks superposition by a fixed, universal amount. Two equal weak sources pull only √2 times as hard as one, not twice as hard. In Newtonian gravity with any amount of dark matter the ratio is exactly 1.

## How it follows from the hypothesis
1. Take a₀ from the hypothesis. The window gives a₀ ≥ 1e-10 > 0.
2. Rescaling lemma (`tendsto_mul_right_F`): for c > 0, the map s ↦ s·c sends the filter 0⁺ into itself.
3. Scaled deep-MOND limit (`scaled`): the hypothesis says law(z)/√(a₀ z) → 1 as z → 0⁺. Put z = s·c, use √(a₀ s c) = √(a₀ s)·√c for s > 0, and multiply by √c. This gives law(s·c)/√(a₀ s) → √c as s → 0⁺.
4. Apply step 3 with c = x+y, c = x and c = y. The three accelerations, each divided by the common factor √(a₀ s), tend to √(x+y), √x and √y.
5. The denominator limit √x + √y is nonzero, so the quotient of these limits tends to √(x+y)/(√x+√y).
6. Cancel the common factor (`ratio_id`). For s > 0 the boost inequality law(z) ≥ z > 0 makes law(sx) + law(sy) > 0, and √(a₀ s) > 0. So the quotient in step 5 equals law(s(x+y)) / (law(sx) + law(sy)) eventually, and the limit carries over.

## Why the hypothesis is needed
The modelling assumptions in `World` allow `law = id`, which is Newtonian dynamics. The world `wNewt` does this and gets its flat rotation curves from a growing dark halo. There the ratio equals s(x+y)/(sx+sy) = 1 for every s > 0. For x = y = 1, Result would force 1 = √2/2, which is false (`needs`). The failure of superposition comes from the deep-MOND square-root law. Adding dark matter cannot produce it, because dark mass adds linearly to the source.

```lean
/-- Weak-field breakdown of superposition: two collinear sources with Newtonian fields in
ratio `x : y`, scaled down together by `s → 0⁺`. The true combined acceleration divided by
the sum of the separate true accelerations tends to `√(x+y)/(√x+√y)`, which is below 1. -/
def Result (w : World) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    Filter.Tendsto (fun s : ℝ => w.law (s * (x + y)) / (w.law (s * x) + w.law (s * y)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt (x + y) / (Real.sqrt x + Real.sqrt y)))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline matches Result. Result says that in the weak-field limit s→0⁺, the ratio law(s(x+y)) / (law(sx)+law(sy)) tends to √(x+y)/(√x+√y). The English then claims more than that, and Result proves none of it:
  - that the ratio is always strictly below 1 and drops to 1/√2 at x = y (true, but not part of Result);
  - that in Newtonian gravity with any amount of dark matter the ratio is exactly 1 (not part of Result; `needs` only checks the single case law = id);
  - that the breakdown is a "fixed, universal amount", when the limit depends on x:y.

  The headline also calls this "gravity from weak sources" in MOND generally. The model is narrower: a scalar law applied to the magnitude of the summed field, for collinear sources only, which works like a 1D algebraic version of QUMOND. In AQUAL or QUMOND with sources at different positions, the field equation is nonlinear and gives a different combination rule. Applying "two equal weak sources pull only √2 times as hard as one" to MOND gravity in general overstates the model. The task says "no more", so this fails.
- **FROM_WILD:** The proof uses only one clause of the hypothesis, the asymptotic law(z)/√(a₀z) → 1. Its other use is law ≥ x > 0, which only makes the denominator nonzero. It does not use:
  - the a₀ window (the limit does not depend on a₀);
  - the clause that dark matter is at most 10% of baryons, which is the wild "most dark matter is a mistake" part;
  - `orbit` or `flat`.

  The result is just this: if f(z) ~ C·z^{1/2} as z→0, then f(s(x+y))/(f(sx)+f(sy)) → √(x+y)/(√x+√y). That is elementary asymptotics of degree-½ homogeneity, a direct restatement of the deep-MOND clause. The `notAlways`/`needs` check (law = id gives 1) only shows that the square-root clause is needed, which is trivially true of any consequence of it. It is not evidence that Result depends on the substantive physics.
- **NOVELTY:** That deep-MOND forces don't superpose is textbook MOND. The algebraic form is the same √-scaling. The exact deep-MOND two-body force, g = Q·√(GMa₀)/r with Q = 2(1−q_A^{3/2}−q_B^{3/2})/(3q_Aq_B), was derived by Milgrom (1994 for AQUAL, 2010 for QUMOND). It is the full-geometry version of this toy ratio, and it depends on how the mass is split in the same way. Bekenstein and Milgrom (1984) and later work on the external field effect make the nonlinearity central to the theory. Milgrom's 2025 paper "Is MOND necessarily nonlinear?" even questions whether the nonlinearity is required, so stating it as a universal MOND consequence is itself contestable.
- **Verdict:** Not worth keeping. It is a trivial corollary of the deep-MOND scaling clause. It does not test the "little dark matter" claim, and its physics content (deep MOND breaks superposition) is well known.

Sources:
- [Milgrom: interplay of internal and external accelerations](https://astroweb.case.edu/ssm/mond/milgromonefe.html)
- [Banik & Zhao 2021, arXiv:2110.06936 (deep-MOND two-body Q formula; Milgrom 1994/2010; superposition of phantom dark matter halos violated)](https://arxiv.org/pdf/2110.06936)
- [Milgrom 2025, "Is MOND necessarily nonlinear?", arXiv:2503.07106](https://arxiv.org/abs/2503.07106)
- [Zhao et al. 2010, arXiv:0911.5464](https://arxiv.org/pdf/0911.5464)
- [Exact rotation curves with Bekenstein–Milgrom MOND, arXiv:2103.01142](https://arxiv.org/pdf/2103.01142)
