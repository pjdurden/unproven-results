-- @@ Hyp
open Matrix
open scoped ComplexOrder

/-! A finite-dimensional model of black-hole formation and evaporation.
The Hilbert space `ℂ^n` is the space of asymptotic states: the matter that
falls in is described by a density matrix before collapse. After complete
evaporation, the outgoing radiation is described by a density matrix on the
same space. The process of collapse plus evaporation is a linear map `evap`
on density matrices, the "superscattering" operator in Hawking's terms.
The only modelling assumptions are linearity, trace preservation
(probability conservation) and positivity preservation. Unitary evolution
`ρ ↦ U ρ U†` is allowed, and so is non-unitary evolution. -/

/-- Density matrix `|ψ⟩⟨ψ|` of a pure state `ψ`. -/
def pureState {n : ℕ} (ψ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec ψ (star ψ)

/-- Purity `Tr(ρ²)`. For a normalised density matrix this is `1` exactly when
the state is pure, and less than `1` when it is mixed. -/
def purity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * ρ).trace.re

structure World : Type where
  /-- dimension of the asymptotic Hilbert space -/
  n : ℕ
  /-- map from the state of the infalling matter to the state of the final radiation -/
  evap : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ
  /-- probability conservation -/
  trace_pres : ∀ ρ, (evap ρ).trace = ρ.trace
  /-- physical states are sent to physical states -/
  pos_pres : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → (evap ρ).PosSemidef

/-- The claim that black holes destroy information: evaporation sends some
normalised pure state to a mixed state, so evolution is not unitary. -/
def Hypothesis (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ purity (w.evap (pureState ψ)) < 1

/-! ### Witnesses -/

/-- Complete depolarisation on a qubit: `ρ ↦ Tr(ρ) · I/2`. -/
def depol : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := diagonal (fun _ => ρ.trace * ((1/2 : ℝ) : ℂ))
  map_add' A B := by
    ext i j
    by_cases h : i = j <;> simp [h, trace_add, add_mul]
  map_smul' a A := by
    ext i j
    by_cases h : i = j <;> simp [h, trace_smul, mul_assoc]

theorem depol_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depol ρ = diagonal (fun _ => ρ.trace * ((1/2 : ℝ) : ℂ)) := rfl

theorem depol_trace (ρ : Matrix (Fin 2) (Fin 2) ℂ) : (depol ρ).trace = ρ.trace := by
  rw [depol_apply, trace_diagonal, Fin.sum_univ_two]
  push_cast
  ring

theorem depol_pos (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    (depol ρ).PosSemidef := by
  rw [depol_apply]
  exact posSemidef_diagonal_iff.mpr fun _ =>
    mul_nonneg hρ.trace_nonneg (Complex.zero_le_real.mpr (by norm_num))

/-- A world in which the evaporation is maximally information-destroying. -/
def evapWorld : World where
  n := 2
  evap := depol
  trace_pres := depol_trace
  pos_pres := depol_pos

/-- A world with trivially unitary evolution. -/
def unitaryWorld : World where
  n := 1
  evap := LinearMap.id
  trace_pres := fun _ => rfl
  pos_pres := fun _ h => h

def e0 : Fin 2 → ℂ := ![1, 0]

theorem purity_one (ψ : Fin 1 → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    purity (pureState ψ) = 1 := by
  have h1 : star (ψ 0) * ψ 0 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.star_apply] using h
  have hP : pureState ψ = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply_eq]
    show ψ 0 * star (ψ 0) = 1
    rw [mul_comm]
    exact h1
  unfold purity
  rw [hP, Matrix.one_mul, Matrix.trace_one]
  simp

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨evapWorld, ?_⟩
  unfold Hypothesis
  refine ⟨e0, ?_, ?_⟩
  · show star e0 ⬝ᵥ e0 = 1
    simp [e0, dotProduct, Fin.sum_univ_two]
  · show purity (depol (pureState e0)) < 1
    have ht : (pureState e0).trace = 1 := by
      rw [Matrix.trace_fin_two]
      show e0 0 * star (e0 0) + e0 1 * star (e0 1) = 1
      simp [e0]
    have key : (depol (pureState e0) * depol (pureState e0)).trace = ((1/2 : ℝ) : ℂ) := by
      rw [depol_apply, ht, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
      push_cast
      ring
    unfold purity
    rw [key, Complex.ofReal_re]
    norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Hypothesis at h
  obtain ⟨ψ, hψ, hlt⟩ := h
  have h1 : purity (pureState (ψ : Fin 1 → ℂ)) = 1 := purity_one ψ hψ
  have h2 : purity (unitaryWorld.evap (pureState ψ)) = 1 := h1
  linarith

-- @@ Stmt
open Matrix
open scoped ComplexOrder

/-- Evaporation cannot be inverted, on either side, by any linear map that preserves
positivity: the radiation cannot be decoded, and the hole cannot be steered. -/
def Result (w : World) : Prop :=
  (¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
      (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
      R ∘ₗ w.evap = LinearMap.id) ∧
  (¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
      (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
      w.evap ∘ₗ R = LinearMap.id)

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma inv_comm {n : ℕ} (f g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (h : f ∘ₗ g = LinearMap.id) : g ∘ₗ f = LinearMap.id := by
  have hfg : ∀ a, f (g a) = a := fun a => LinearMap.congr_fun h a
  have hinj : Function.Injective g := by
    intro a b hab
    calc a = f (g a) := (hfg a).symm
      _ = f (g b) := by rw [hab]
      _ = b := hfg b
  have hsurj : Function.Surjective g := by
    first
    | exact LinearMap.injective_iff_surjective.mp hinj
    | exact LinearMap.surjective_of_injective hinj
    | exact Module.End.injective_iff_surjective.mp hinj
    | exact Module.End.surjective_of_injective hinj
  apply LinearMap.ext
  intro X
  obtain ⟨Y, rfl⟩ := hsurj X
  show g (f (g Y)) = g Y
  rw [hfg Y]

lemma smul_mv {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma pure_psd {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star ψ

lemma pure_trace {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (pureState ψ).trace = 1 := by
  rw [← hψ]
  simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma pure_sandwich {n : ℕ} (ψ : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    pureState ψ * A * pureState ψ = (star ψ ⬝ᵥ (A *ᵥ ψ)) • pureState ψ := by
  ext i j
  simp only [pureState, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma pure_idem {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  have h := pure_sandwich ψ 1
  rwa [Matrix.mul_one, Matrix.one_mulVec, hψ, one_smul] at h

lemma pure_trace_mul {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (pureState ψ * M).trace = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  calc (pureState ψ * M).trace = (pureState ψ * pureState ψ * M).trace := by
        rw [pure_idem ψ hψ]
    _ = (pureState ψ * M * pureState ψ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = _ := by
        rw [pure_sandwich, Matrix.trace_smul, pure_trace ψ hψ, smul_eq_mul, mul_one]

lemma eq_zero_of_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : ∀ v, M *ᵥ v = 0) :
    M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma below_pure {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) (s t : ℂ) (ht : 0 < t) (hA : A.PosSemidef)
    (hPA : (s • pureState ψ - t • A).PosSemidef) :
    ∃ b : ℂ, A = b • pureState ψ := by
  have hidem := pure_idem ψ hψ
  have hker : ∀ y, pureState ψ *ᵥ y = 0 → A *ᵥ y = 0 := by
    intro y hy
    have h1 := hPA.dotProduct_mulVec_nonneg (x := y)
    have h2 := hA.dotProduct_mulVec_nonneg (x := y)
    rw [sub_mulVec, smul_mv, smul_mv, hy, smul_zero, zero_sub,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at h1
    have h3 : t * (star y ⬝ᵥ (A *ᵥ y)) = 0 :=
      le_antisymm (neg_nonneg.mp h1) (mul_nonneg ht.le h2)
    have h4 : star y ⬝ᵥ (A *ᵥ y) = 0 := (mul_eq_zero.mp h3).resolve_left ht.ne'
    exact (hA.dotProduct_mulVec_zero_iff (x := y)).mp h4
  have hAP : A * pureState ψ = A := by
    have h0 : A * (1 - pureState ψ) = 0 := by
      apply eq_zero_of_mulVec
      intro v
      rw [← Matrix.mulVec_mulVec]
      apply hker
      rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hidem, sub_self, Matrix.zero_mulVec]
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have hPA' : pureState ψ * A = A := by
    have hAH : Aᴴ = A := hA.isHermitian.eq
    have hPH : (pureState ψ)ᴴ = pureState ψ := (pure_psd ψ).isHermitian.eq
    calc pureState ψ * A = (pureState ψ)ᴴ * Aᴴ := by rw [hAH, hPH]
      _ = (A * pureState ψ)ᴴ := (conjTranspose_mul A (pureState ψ)).symm
      _ = A := by rw [hAP, hAH]
  refine ⟨star ψ ⬝ᵥ (A *ᵥ ψ), ?_⟩
  calc A = pureState ψ * A * pureState ψ := by rw [hPA', hAP]
    _ = _ := pure_sandwich ψ A

lemma no_inverse (w : World) (hH : Hypothesis w)
    (R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ)
    (hRpos : ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef)
    (hR : R ∘ₗ w.evap = LinearMap.id) : False := by
  obtain ⟨ψ, hψ, hmix⟩ := hH
  have hR' : w.evap ∘ₗ R = LinearMap.id := inv_comm R w.evap hR
  have h1 : ∀ X, R (w.evap X) = X := fun X => LinearMap.congr_fun hR X
  have h2 : ∀ X, w.evap (R X) = X := fun X => LinearMap.congr_fun hR' X
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = w.evap (pureState ψ) := ⟨_, rfl⟩
  have hσpsd : σ.PosSemidef := by rw [hσ]; exact w.pos_pres _ (pure_psd ψ)
  have hσtr : σ.trace = 1 := by rw [hσ, w.trace_pres]; exact pure_trace ψ hψ
  have hRσ : R σ = pureState ψ := by rw [hσ]; exact h1 _
  rw [← hσ] at hmix
  have hσH : σᴴ = σ := hσpsd.isHermitian.eq
  obtain ⟨k, hk⟩ : ∃ k, σ k k ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ k, σ k k = 0 := fun k => by
      by_contra hne
      exact hcon ⟨k, hne⟩
    have h0 : σ.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, hcon', Finset.sum_const_zero]
    exact one_ne_zero (hσtr.symm.trans h0)
  let e : Fin w.n → ℂ := fun a => if a = k then 1 else 0
  have hse : star e = e := by
    funext a
    simp only [Pi.star_apply, e]
    split_ifs <;> simp
  have hq : star e ⬝ᵥ (σ *ᵥ e) = σ k k := by
    rw [hse]
    simp [e, dotProduct, Matrix.mulVec]
  have he1 : star e ⬝ᵥ e = 1 := by
    rw [hse]
    simp [e, dotProduct]
  have hXkk : pureState e k k = 1 := by
    show e k * star (e k) = 1
    simp [e]
  have hcpos : 0 < σ k k := by
    have := hσpsd.dotProduct_mulVec_nonneg (x := e)
    rw [hq] at this
    exact lt_of_le_of_ne this (Ne.symm hk)
  have hcstar : star (σ k k) = σ k k := hσpsd.isHermitian.apply k k
  have hXpsd : (pureState e).PosSemidef := pure_psd e
  have hXH : (pureState e)ᴴ = pureState e := hXpsd.isHermitian.eq
  have hXσX : pureState e * σ * pureState e = (σ k k) • pureState e := by
    rw [pure_sandwich, hq]
  have hBpsd : (σ * pureState e * σ).PosSemidef := by
    have := hXpsd.conjTranspose_mul_mul_same σ
    rwa [hσH] at this
  have hD : ((σ k k) • ((σ k k) • σ - σ * pureState e * σ)).PosSemidef := by
    have hM := hσpsd.conjTranspose_mul_mul_same
      ((σ k k) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ) - pureState e * σ)
    have hMH : ((σ k k) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ) - pureState e * σ)ᴴ
        = (σ k k) • 1 - σ * pureState e := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
        hσH, hXH, hcstar]
    rw [hMH] at hM
    have key : σ * (pureState e * (σ * (pureState e * σ)))
        = (σ k k) • (σ * (pureState e * σ)) := by
      rw [← Matrix.mul_assoc (pureState e) σ (pureState e * σ),
        ← Matrix.mul_assoc (pureState e * σ) (pureState e) σ, hXσX, smul_mul_assoc,
        mul_smul_comm]
    have expand : ((σ k k) • (1 : Matrix (Fin w.n) (Fin w.n) ℂ) - σ * pureState e) * σ
        * ((σ k k) • 1 - pureState e * σ)
        = (σ k k) • ((σ k k) • σ - σ * pureState e * σ) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        mul_assoc, smul_sub, smul_smul]
      rw [key]
      abel
    rw [expand] at hM
    exact hM
  have hRB : (R (σ * pureState e * σ)).PosSemidef := hRpos _ hBpsd
  have hRD : ((σ k k * σ k k) • pureState ψ - (σ k k) • R (σ * pureState e * σ)).PosSemidef := by
    have := hRpos _ hD
    rwa [map_smul, map_sub, map_smul, hRσ, smul_sub, smul_smul] at this
  obtain ⟨b, hb⟩ := below_pure ψ hψ (R (σ * pureState e * σ)) (σ k k * σ k k) (σ k k)
    hcpos hRB hRD
  have hBσ : σ * pureState e * σ = b • σ := by
    rw [← h2 (σ * pureState e * σ), hb, map_smul, ← hσ]
  have hXBX : pureState e * (σ * pureState e * σ) * pureState e
      = (σ k k * σ k k) • pureState e := by
    calc pureState e * (σ * pureState e * σ) * pureState e
        = (pureState e * σ * pureState e) * σ * pureState e := by simp only [mul_assoc]
      _ = (σ k k * σ k k) • pureState e := by
        rw [hXσX, smul_mul_assoc, smul_mul_assoc, hXσX, smul_smul]
  have hXBX' : pureState e * (σ * pureState e * σ) * pureState e
      = (b * σ k k) • pureState e := by
    rw [hBσ, mul_smul_comm, smul_mul_assoc, hXσX, smul_smul]
  have hbc : b = σ k k := by
    have := congrFun (congrFun (hXBX.symm.trans hXBX') k) k
    simp only [Matrix.smul_apply, smul_eq_mul, hXkk, mul_one] at this
    exact (mul_right_cancel₀ hk this).symm
  have hb0 : b ≠ 0 := by rw [hbc]; exact hk
  have htrB : (σ * pureState e * σ).trace = star e ⬝ᵥ ((σ * σ) *ᵥ e) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      pure_trace_mul e he1]
  have hbd : b = star e ⬝ᵥ ((σ * σ) *ᵥ e) := by
    rw [← htrB, hBσ, Matrix.trace_smul, hσtr, smul_eq_mul, mul_one]
  have hsq : (σ * pureState e * σ) * (σ * pureState e * σ)
      = (star e ⬝ᵥ ((σ * σ) *ᵥ e)) • (σ * pureState e * σ) := by
    calc (σ * pureState e * σ) * (σ * pureState e * σ)
        = σ * (pureState e * (σ * σ) * pureState e) * σ := by simp only [mul_assoc]
      _ = _ := by rw [pure_sandwich, mul_smul_comm, smul_mul_assoc]
  have hidσ : σ * σ = σ := by
    have h := hsq
    rw [hBσ, ← hbd, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul] at h
    have h' := congrArg (fun M => (b * b)⁻¹ • M) h
    simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hb0 hb0), one_smul] at h'
    exact h'
  have hpur : purity σ = 1 := by
    unfold purity
    rw [hidσ, hσtr, Complex.one_re]
  rw [hpur] at hmix
  exact lt_irrefl _ hmix

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Result
  refine ⟨?_, ?_⟩
  · rintro ⟨R, hRpos, hR⟩
    exact no_inverse w hH R hRpos hR
  · rintro ⟨R, hRpos, hR⟩
    exact no_inverse w hH R hRpos (inv_comm w.evap R hR)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  unfold Result
  intro h
  exact h.1 ⟨LinearMap.id, fun _ hρ => hρ, LinearMap.ext fun _ => rfl⟩
