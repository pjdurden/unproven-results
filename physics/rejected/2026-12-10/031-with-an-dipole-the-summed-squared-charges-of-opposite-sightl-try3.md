# With an α dipole, the summed squared charges of opposite sightlines are the same everywhere, but the summed charges fall short along the axis

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [031-with-an-dipole-the-summed-squared-charges-of-opposite-sightl-try3.lean](031-with-an-dipole-the-summed-squared-charges-of-opposite-sightl-try3.lean)

## Result
Infer the elementary charge in each sky direction n from e(n) = √(4π ε₀ ħ c α(n)). If α has a true sky dipole, three things hold for some constant K > 0:

1. **Same everywhere:** for every pair of opposite sightlines, e(n)² + e(−n)² = K. Here K = 2·4π ε₀ ħ c α₀, so K does not depend on direction.
2. **Upper bound:** for every pair, e(n) + e(−n) ≤ √(2K) = 2e₀, where e₀ = √(4π ε₀ ħ c α₀) is the charge for the mean value of α.
3. **Strict gap:** at least one pair of opposite sightlines falls strictly below that bound.

In physical terms, averaging the inferred charge over opposite directions does not recover the charge for the mean α. It underestimates it, and the gap shows up along the dipole axis. If α were the same in every direction, the pair average would equal 2e₀ exactly in every direction.

## How it follows from the hypothesis
1. If n is a unit vector, so is −n, and (−n)·d = −(n·d) (`unit_neg`, `dot_neg_left`).
2. α is positive on unit directions, so e(n)² = k·α(n) with k = 4π ε₀ ħ c > 0 (`kconst_pos`, `charge_sq`).
3. Put in the dipole: k·α₀(1 + A n·d) + k·α₀(1 − A n·d) = 2kα₀ = K. The dipole term cancels between n and −n.
4. (x + y)² = 2(x² + y²) − (x − y)² ≤ 2K. Since x + y ≥ 0, this gives x + y ≤ √(2K).
5. Take n = d. Then e(d)² = kα₀(1 + A) and e(−d)² = kα₀(1 − A). Their difference is 2kα₀A, which is not zero because A ≠ 0. So e(d) ≠ e(−d), (x − y)² > 0, and the inequality in step 4 becomes strict. Taking square roots keeps it strict.

## Why the hypothesis is needed
Take a world where α = 1/137 in every direction. Then e(n) = e(−n) for every n, so e(n) + e(−n) = √(2(e(n)² + e(−n)²)) exactly. The strict gap in item 3 never happens, so Result fails (`needs`). The gap exists only because the dipole amplitude is nonzero. Positivity of α alone is not enough to produce it.

```lean
/-- The constant 4π ε₀ ħ c that converts α into e². -/
def kconst (w : World) : ℝ := 4 * Real.pi * w.eps0 * w.hbar * w.c

/-- For some K > 0: every pair of opposite sightlines has the same e(n)² + e(-n)² = K,
the charge sum e(n) + e(-n) is at most √(2K), and some pair falls strictly short. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = K) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → w.charge n + w.charge (-n) ≤ Real.sqrt (2 * K)) ∧
    ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n + w.charge (-n) < Real.sqrt (2 * K)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says more than the Lean. The title says the summed charges "fall short along the axis", and the text says "the gap shows up along the dipole axis". Result only says some pair n, −n falls strictly short. It never names the axis. The English also says K = 2·4πε₀ħcα₀ and √(2K) = 2e₀, but Result only says some K > 0 exists. The claim about the constant-α world ("would equal 2e₀ exactly") belongs to the `needs` lemma, not to Result. Those extra details are probably true, but they are not what Result states.
- **FROM_WILD.** The hypothesis enters in one small way: a dipole makes α(n) + α(−n) the same for every n and not zero. Everything after that is a textbook fact. The square root is strictly concave, so √x + √y ≤ √(2(x+y)), with equality only when x = y. Any α that is not constant but has a fixed antipodal sum gives the same Result. So the dipole is just one instance of a general inequality, and nothing in the argument depends on the physics of a varying α.
  - The "charge" is a modelling artefact. It is defined as √(k·α(n)) with ε₀, ħ and c held fixed, so e(n) is just √α with a different name. The physics conclusion ("averaging over opposite directions underestimates e₀") restates Jensen's inequality for √ of a dipole. It says nothing new about variation of the constants, the equivalence principle, or anything observable.
- **NOVELTY.** The maths (concavity of √, quadratic-mean/arithmetic-mean inequality) is standard. I searched for "fine-structure constant dipole Webb 2010 elementary charge variation antipodal directions". It found Webb et al. and follow-ups such as King et al. 2012 and Pinho & Martins 2016, which discuss pole/anti-pole sensitivity and a dipole amplitude of about 8–9 ppm. Nothing treats an "inferred elementary charge sum" as a result, and none is needed, because the content is trivially known. Sources: [arXiv:1008.3907](https://arxiv.org/abs/1008.3907), [ar5iv 1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907), [King et al. arXiv:1202.4758](https://arxiv.org/pdf/1202.4758v1.pdf), [Pinho & Martins arXiv:1603.04498](https://arxiv.org/pdf/1603.04498), [Berengut et al. arXiv:1009.0591](https://arxiv.org/pdf/1009.0591).
- **Verdict:** Not worth keeping.
