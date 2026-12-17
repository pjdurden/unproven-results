# A sky dipole in α gives the same total antipodal asymmetry on every orthogonal triad of sightlines

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-gives-the-same-total-antipodal-asymmetry-on-try3.lean](031-a-sky-dipole-in-gives-the-same-total-antipodal-asymmetry-on-try3.lean)

## Result
Take any three mutually perpendicular sky directions e₁, e₂, e₃. For each one, subtract α in the opposite direction from α in that direction. Square the three differences and add them. There is one strictly positive number K such that this total equals K for every orthogonal triad, whatever its orientation. A survey that measures α along three orthogonal pairs of opposite directions therefore gets the same total however its axes are placed.

## How it follows from the hypothesis
1. Negating a unit vector gives another unit vector, and dot(−n, d) = −dot(n, d).
2. Each member of an orthonormal triad is a unit vector. By the dipole law, α(eᵢ) − α(−eᵢ) = 2α₀A(eᵢ·d). The constant term α₀ cancels and only the linear dipole term is left.
3. Parseval in ℝ³: let E be the 3×3 matrix whose rows are e₁, e₂, e₃. Because the rows are orthonormal, E Eᵀ = 1. So E is invertible and its inverse is Eᵀ. That gives Eᵀ E = 1, so the columns are orthonormal too. Expanding the sum then gives Σᵢ (eᵢ·d)² = d·d.
4. The squared differences therefore add up to 4α₀²A²(d·d) = 4α₀²A². This value does not depend on the triad. It is positive because α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
If α is the same in every direction, every difference α(eᵢ) − α(−eᵢ) is zero. The total is then 0, so no positive K exists. The theorem `needs` proves this. The dipole form is also what makes step 2 work: α is exactly a constant plus a term linear in n, and that turns the sum into the triad-independent Parseval sum. Only the isotropic counterexample is proved here.

```lean
/-- Three sky directions that are mutually perpendicular unit vectors. -/
def Orthonormal3 (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- Every orthogonal triad of antipodal sightline pairs gives the same positive
total squared asymmetry of α. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e : Fin 3 → Fin 3 → ℝ, Orthonormal3 e →
    ∑ i, (w.alpha (e i) - w.alpha (-(e i))) ^ 2 = K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English "Result" section says what the Lean `Result` says, and no more: there is one K > 0, and for every orthonormal triad e the sum over i of (α(eᵢ) − α(−eᵢ))² equals K. The survey sentence is just a reading of that. Two small points. The text cites a theorem `needs` that isn't in the Lean shown here. The English also leaves out the value K = 4α₀²A², which is fine because the Result only asserts that some K exists.
- **From the wild part:** No. Strip away the physics and the Result is a standard linear-algebra fact. If f(n) = a + b·n on the unit sphere, then the antipodal difference f(n) − f(−n) = 2b·n picks out the vector b. Parseval then gives Σᵢ (eᵢ·b)² = |b|² for any orthonormal frame. That holds for any affine function on the sphere, whatever α stands for. Here b = α₀A·d with |d| = 1.
  - The hypothesis contributes only one thing: that the dipole vector α₀A·d is nonzero, which makes K positive.
  - Nothing in the proof touches what makes the claim wild. That would be an actual cosmological variation of α, with its consequences for chemistry or the equivalence principle.
  - The World fields c, ħ, ε₀ and `World.charge` are decorative; the Result never uses them.
  - The Result is really a restatement of "the function is an exact pure dipole with a nonzero amplitude", passed through a rotation-invariance identity.
  - The model is also more rigid than the source. Webb et al. fit a dipole plus noise, and with that the triad sum would not be exactly the same for every triad. So the "survey gets the same total" reading does not carry over to real data.
- **Novelty:** The identity Σᵢ (eᵢ·d)² = |d|², and the fact that a dipole's power is rotation-invariant, are textbook material. Under the name ℓ=1 power, C₁ ∝ |dipole vector|², this is standard in CMB and radio-dipole analysis. Estimating a dipole amplitude from differences between opposite hemispheres or antipodal regions is also standard in cosmic-dipole work. My search turned up no paper stating this exact "orthogonal triad of antipodal pairs" sum for α, but that is because it is too elementary for anyone to publish, not because it is new.
- **Verdict:** Not worth keeping. The Result holds by elementary mathematics once you assume a nonzero linear function on the sphere. The wild physics plays no part in it.

Searches: "dipole amplitude rotationally invariant sum of squares orthogonal axes antipodal difference estimator fine-structure constant dipole". The closest results were about dipole estimators:
- [Colloquium: The Cosmic Dipole Anomaly (arXiv:2505.23526)](https://arxiv.org/pdf/2505.23526)
- [The Cosmic Radio Dipole: Estimators and Frequency Dependence (arXiv:2010.08366)](https://arxiv.org/pdf/2010.08366)
- [Capturing statistical isotropy violation with rotational averages (arXiv:2605.04983)](https://arxiv.org/pdf/2605.04983)
- [Cosmic Multipoles in Galaxy Surveys II (arXiv:2509.20651)](https://arxiv.org/pdf/2509.20651)

Source hypothesis: https://arxiv.org/abs/1008.3907
