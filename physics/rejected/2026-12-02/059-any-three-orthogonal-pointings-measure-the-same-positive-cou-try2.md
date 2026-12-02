# Any three orthogonal pointings measure the same positive count-residual power

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [059-any-three-orthogonal-pointings-measure-the-same-positive-cou-try2.lean](059-any-three-orthogonal-pointings-measure-the-same-positive-cou-try2.lean)

## Result
Let the count residual in a direction n be the observed source count minus the count predicted from the CMB temperature map, assuming matter shares the CMB rest frame. So the residual is `counts(n) − n̄(1 + (2 + x(1+α))(T(n)/T0 − 1))`.

Take three telescope pointings along any orthonormal triad (b₁, b₂, b₃). Add up the squares of the three residuals. This "triad power" is the same number P for every triad, whatever its orientation, and P > 0.

So the mismatch cannot hide from any orthogonal three-pointing survey. No orientation of the triad gives a smaller or larger signal. Three measurements are always enough to detect it, and the quantity they measure does not depend on rotation. Explicitly, P = (n̄(2 + x(1+α))/c)² ‖v_Mat − v_CMB‖².

## How it follows from the hypothesis
1. `residual_eq`: substitute the kinematic CMB law and the Ellis–Baldwin count law, and cancel T0. The residual at n becomes n̄·A·⟨v_Mat − v_CMB, n⟩/c, where A = 2 + x(1+α). `residual_mk` restates this for a sphere point built from a unit vector.
2. `parseval`: for any orthonormal basis b of ℝ³ and any vector d, Σᵢ ⟨d, bᵢ⟩² = ‖d‖². This follows from Mathlib's `OrthonormalBasis.sum_inner_mul_inner` and the symmetry of the real inner product.
3. `triadPower_eq`: put step 1 into the triad sum, factor out (n̄A/c)², and apply step 2. The triad power equals (n̄A/c)² ‖v_Mat − v_CMB‖² for every orthonormal basis.
4. `amp_pos`: A > 0 because x > 0 and α > 0.
5. `main`: the hypothesis gives v_Mat − v_CMB ≠ 0, so its norm is positive. With n̄ > 0, A > 0 and c > 0, the constant from step 3 is strictly positive. That constant is P.

## Why the hypothesis is needed
If matter and the CMB share a rest frame (v_Mat = v_CMB), step 1 makes the residual zero in every direction. Every triad power is then 0, so no positive P exists. `needs` shows this with the world `mkWorld 0 0`, using the standard basis.

```lean
/-- Observed counts minus the counts predicted from the CMB temperature map if matter
shared the CMB rest frame. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Sum of squared residuals over the three pointings of an orthonormal triad. -/
def triadPower (w : World)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∑ i, (residual w ⟨b i, mem_sphere_zero_iff_norm.2 (b.orthonormal.1 i)⟩) ^ 2

/-- Every orthonormal triad of pointings measures one and the same strictly positive
residual power. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧
    ∀ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), triadPower w b = P
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says that some P > 0 exists and that every orthonormal triad gives the same P. The English claims more. It gives an explicit formula, P = (n̄(2+x(1+α))/c)²‖v_Mat − v_CMB‖², which belongs to the lemma `triadPower_eq`, not to `Result`. It also adds observational readings such as "cannot hide from any survey" and "three measurements are always enough to detect it". Those readings assume ideal, noise-free, full-sky number counts with no clustering dipole and no shot noise. The model rules out exactly the things that matter in the real debate, which are intrinsic clustering dipoles, systematics, masks and evolution of x and α.
- **FROM_WILD.** The proof uses only the modelling assumptions and standard mathematics:
  - The two first-order Doppler/Ellis–Baldwin laws, which are built into `World`, make the residual equal to n̄A⟨v_Mat − v_CMB, n⟩/c.
  - The same P for every triad is Parseval in ℝ³: the squared projections of a vector onto any orthonormal basis sum to its squared norm. This holds in every world, whether the hypothesis is true or false.
  - The hypothesis is used only to get P > 0, through v_Mat − v_CMB ≠ 0 ⇒ ‖v_Mat − v_CMB‖ > 0. That step just restates `Hypothesis`. "A positive residual dipole exists" is the hypothesis rewritten in a different form, not a consequence of it.
  - In the Secrest–Sarkar setup, the residual is by definition the excess dipole minus the kinematic prediction. So `Result` is a restatement, and the wild content of the hypothesis does no real work.
- **NOVELTY.** Two pieces are already standard:
  - Comparing the number-count dipole with the dipole predicted by Ellis–Baldwin from the CMB velocity is the whole basis of the Ellis–Baldwin test.
  - The power of a dipole (an ℓ = 1 mode) is the same under rotation, and the orthonormal-triad sum is the elementary form of that fact.

  I found no paper that states the "triad power" in this exact form. It is a textbook-level combination, though, so I've marked it KNOWN.
- **Searches run:** one, "Ellis–Baldwin test quasar dipole minus CMB kinematic dipole residual velocity difference matter rest frame". It confirmed the A = 2 + x(1+α) amplitude formula and that the test compares the matter-frame dipole with the CMB-frame dipole. It did not find a "triad power" formulation.
- **Verdict:** not worth keeping. It is a restatement of the hypothesis plus Parseval, and the English overclaims both the formula and how much it says about real detection.

Sources:
- [The Ellis–Baldwin test (Secrest et al., 2025 review)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
- [Testing the Cosmological Principle with CatWISE Quasars: A Bayesian Analysis of the Number-Count Dipole](https://arxiv.org/pdf/2212.07733)
- [The CatWISE2020 Quasar dipole: A Reassessment of the Cosmic Dipole Anomaly](https://arxiv.org/pdf/2511.00822)
- [Theoretical systematics in testing the Cosmological Principle with the kinematic quasar dipole](https://arxiv.org/pdf/2212.04925)
- [A&A 2026 DESI quasar dipole](https://www.aanda.org/10.1051/0004-6361/202556955)
- [Testing the cosmological principle with quasars](https://arxiv.org/pdf/2606.00551)
