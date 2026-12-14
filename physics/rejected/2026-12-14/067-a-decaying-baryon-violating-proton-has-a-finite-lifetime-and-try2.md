# A decaying, baryon-violating proton has a finite lifetime, and no conserved charge mixed with electric charge can stand in for baryon number on the proton and lighter species

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [067-a-decaying-baryon-violating-proton-has-a-finite-lifetime-and-try2.lean](067-a-decaying-baryon-violating-proton-has-a-finite-lifetime-and-try2.lean)

## Result

Assume every proton eventually decays and that some open proton channel violates baryon number. Then two things follow:

1. The proton's total decay width is strictly positive, so its lifetime is finite.
2. Take any additive quantum number Φ that is conserved in every decay of the world (for every species, not only the proton), and any rational mixing coefficient c. Then Φ differs from B + c·Q on at least one species no heavier than the proton. Here B is baryon number and Q is electric charge.

So nothing restores baryon conservation in the low-energy sector. No conserved charge matches baryon number exactly on the proton and on every species lighter than it, even if it is mixed with electric charge the way hypercharge is.

## How it follows from the hypothesis

1. **Positive width.** Suppose the proton's width W satisfies W ≤ 0. For t ≥ 0 we have −Wt ≥ 0, so the survival probability exp(−Wt) ≥ 1 + (−Wt) ≥ 1. But the survival probability tends to 0, so eventually it is below 1/2. That is a contradiction, so W > 0. This step uses the first conjunct of the hypothesis.
2. **Setup.** Take the baryon-violating channel F with positive rate from the second conjunct. Fix a conserved Φ and a coefficient c. Suppose, for contradiction, that Φ = B + cQ on every species of mass at most m_p.
3. **The products are light.** All masses are nonnegative. So by kinematics each product x in F satisfies m(x) ≤ Σ_F m < m_p. Therefore Φ(x) = B(x) + cQ(x) for every x in F.
4. **Sum over F.** Summing gives Σ_F Φ = Σ_F B + c·Σ_F Q, with the integer charge sum cast to ℚ.
5. **Apply the conservation laws.** Charge conservation gives Σ_F Q = Q(p). Conservation of Φ gives Σ_F Φ = Φ(p). The assumption applied to the proton itself gives Φ(p) = B(p) + cQ(p).
6. **Contradiction.** Together these give Σ_F B = B(p), which contradicts baryon violation in channel F.

## Why the hypothesis is needed

Take a world with three species:
- a proton (938.272 MeV, Q = 1, B = 1);
- a neutral baryon of 900 MeV;
- a positron.

The only channel is p → (neutral baryon) + e⁺. The proton decays with positive rate, so the survival limit holds, and the channel respects charge conservation and kinematics. But every decay conserves baryon number. So Φ = B with c = 0 is a conserved charge that agrees with baryon number everywhere, and Result fails.

This shows that proton decay alone is not enough; the baryon violation is what makes Result true. Result also fails when the proton is stable (`exWorld 0`), because then the width is 0.

```lean
/-- An additive quantum number conserved in every decay of the world. -/
def Conserved (w : World) (Φ : Fin w.n → ℚ) : Prop :=
  ∀ a F, 0 < w.rate a F → (F.map Φ).sum = Φ a

/-- The proton has positive total width (finite lifetime), and no conserved additive
quantum number agrees with baryon number plus any multiple of electric charge on all
species no heavier than the proton. -/
def Result (w : World) : Prop :=
  0 < width w w.proton ∧
  ∀ Φ : Fin w.n → ℚ, Conserved w Φ → ∀ c : ℚ,
    ∃ a, w.mass a ≤ w.mass w.proton ∧ Φ a ≠ w.baryon a + c * (w.charge a : ℚ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English text says what Result says and no more. It has the same two parts: the proton's width is strictly positive, and for every Φ conserved across the whole world and every rational c, some species with mass at most m_p has Φ ≠ B + cQ. The mass condition "no heavier than" matches ≤, and "conserved in every decay of the world" matches `Conserved`. The English adds nothing beyond Result.
- **From the wild part:** The hypothesis is used, but only trivially. Part 1 (survival probability → 0 implies width > 0) is a basic fact about the exponential function and has nothing to do with physics. Part 2 is the hypothesis's own baryon-violating channel restated. The world already assumes charge conservation, so if B + cQ were conserved on the proton and its decay products (which kinematics makes lighter), B would be conserved too. That contradicts the second part of the hypothesis directly. "Mixing with electric charge" adds nothing, because Q is conserved by assumption and adding a conserved quantity can't hide a violation. The "why the hypothesis is needed" counterexample only shows that the hypothesis gets used, not that the result says anything new. Result is a restatement of "B is violated and Q is conserved", which is a near-tautology. It is not a consequence of protons decaying. It also says nothing physical about B−L, which the known dimension-6 GUT operators do conserve. Here Φ is limited to B + cQ, so Result never touches the interesting question of whether B−L or some other combination survives.
- **Novelty:** The physics is textbook. Proton decay requires B violation, charge is conserved, and GUT dimension-6 operators violate B+L but conserve B−L, so the relevant combinations of conserved charges are well understood. I found no paper stating this exact lemma, because it is too trivial for anyone to write up. Calling it NOT FOUND would only mean it isn't worth publishing, so I marked it KNOWN.
- **Searches:** One search: "proton decay baryon number violation conserved B-L linear combination charge hypercharge". The sources:
  - [Wikipedia: Proton decay](https://en.wikipedia.com/wiki/Proton_decay) covers B violation, dimension-6 operators conserving B−L and violating B+L, and the anomaly.
  - [arXiv:2306.02401](https://arxiv.org/pdf/2306.02401) is a proton decay review.
  - [arXiv:hep-ph/9811442](https://arxiv.org/pdf/hep-ph/9811442) discusses B−L and proton decay in GUTs.
- **Verdict:** Not worth keeping. Result is a decorated restatement of the hypothesis's baryon-violation part combined with the model's assumption of charge conservation.
