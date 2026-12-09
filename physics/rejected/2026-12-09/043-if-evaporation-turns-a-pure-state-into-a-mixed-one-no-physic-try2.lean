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

/-- Every linear map that exactly undoes evaporation sends some physical
(positive semidefinite) state to an unphysical one. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ, R (w.evap ρ) = ρ) →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ ¬ (R ρ).PosSemidef

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem vmv_mulVec {n : ℕ} (a b x : Fin n → ℂ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dot_star {n : ℕ} (a b : Fin n → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem tr_vmv {n : ℕ} (a b : Fin n → ℂ) : (vecMulVec a b).trace = b ⬝ᵥ a := by
  simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem tr_sq_vmv {n : ℕ} (a b : Fin n → ℂ) :
    (vecMulVec a b * vecMulVec a b).trace = (vecMulVec a b).trace ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, sq,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ct_vmv {n : ℕ} (a b : Fin n → ℂ) :
    (vecMulVec a b)ᴴ = vecMulVec (star b) (star a) := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem vmv_psd {n : ℕ} (w : Fin n → ℂ) : (vecMulVec w (star w)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · show (vecMulVec w (star w))ᴴ = vecMulVec w (star w)
    rw [ct_vmv, star_star]
  · rw [vmv_mulVec, dotProduct_smul, smul_eq_mul, dot_star x w, mul_comm]
    exact star_mul_self_nonneg _

theorem exists_unit_q {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) : ∃ v : Fin n → ℂ, star v ⬝ᵥ σ *ᵥ v = 1 := by
  have hex : ∃ i, 0 < (σ i i).re := by
    by_contra h
    push_neg at h
    have h1 : (σ.trace).re ≤ 0 := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonpos fun i _ => h i
    rw [htr] at h1
    norm_num at h1
  obtain ⟨i, hi⟩ := hex
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℂ, e = fun k => if k = i then 1 else 0 := ⟨_, rfl⟩
  have hse : star e = e := by
    rw [he]
    funext k
    by_cases h : k = i <;> simp [h]
  have hqe : star e ⬝ᵥ σ *ᵥ e = σ i i := by
    rw [hse, he]
    simp [dotProduct, mulVec, mul_ite, ite_mul, Finset.sum_ite_eq']
  have h0 : 0 ≤ σ i i := by
    have := hσ.dotProduct_mulVec_nonneg e
    rwa [hqe] at this
  have him : (σ i i).im = 0 := by
    have := (Complex.le_def.mp h0).2
    simp at this
    linarith
  have hre : ((σ i i).re : ℂ) = σ i i := Complex.ext (by simp) (by simp [him])
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (σ i i).re := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hi
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hss : s * s = (σ i i).re := by rw [hs]; exact Real.mul_self_sqrt hi.le
  refine ⟨((s⁻¹ : ℝ) : ℂ) • e, ?_⟩
  have hc : star ((s⁻¹ : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hqe, ← hre, hc]
  simp only [smul_eq_mul]
  have key : s⁻¹ * (s⁻¹ * (σ i i).re) = 1 := by
    rw [← hss]
    calc s⁻¹ * (s⁻¹ * (s * s)) = (s⁻¹ * s) * (s⁻¹ * s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs0, one_mul]
  exact_mod_cast key

theorem schur_psd {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.PosSemidef)
    (v : Fin n → ℂ) (hv : star v ⬝ᵥ σ *ᵥ v = 1) :
    (σ - vecMulVec (σ *ᵥ v) (star (σ *ᵥ v))).PosSemidef := by
  have hH : σᴴ = σ := hσ.1
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · show (σ - vecMulVec (σ *ᵥ v) (star (σ *ᵥ v)))ᴴ = σ - vecMulVec (σ *ᵥ v) (star (σ *ᵥ v))
    rw [conjTranspose_sub, hH, ct_vmv, star_star]
  · have key1 : star v ⬝ᵥ σ *ᵥ x = star (σ *ᵥ v) ⬝ᵥ x := by
      rw [dotProduct_mulVec, star_mulVec, hH]
    have key2 : star x ⬝ᵥ σ *ᵥ v = star (star (σ *ᵥ v) ⬝ᵥ x) := dot_star x (σ *ᵥ v)
    have hy := hσ.dotProduct_mulVec_nonneg (x - (star (σ *ᵥ v) ⬝ᵥ x) • v)
    have expand : star (x - (star (σ *ᵥ v) ⬝ᵥ x) • v) ⬝ᵥ σ *ᵥ (x - (star (σ *ᵥ v) ⬝ᵥ x) • v)
        = star x ⬝ᵥ (σ - vecMulVec (σ *ᵥ v) (star (σ *ᵥ v))) *ᵥ x := by
      simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_mulVec, sub_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, vmv_mulVec, smul_eq_mul,
        key1, key2, hv]
      ring
    rw [← expand]
    exact hy

theorem mulVec_eq_of_le_pure {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (hPX : (pureState ψ - X).PosSemidef)
    (x : Fin n → ℂ) : X *ᵥ x = (star ψ ⬝ᵥ x) • (X *ᵥ ψ) := by
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → ℂ, x' = x - (star ψ ⬝ᵥ x) • ψ := ⟨_, rfl⟩
  have hperp : star ψ ⬝ᵥ x' = 0 := by
    rw [hx', dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
  have hP : pureState ψ *ᵥ x' = 0 := by
    rw [pureState, vmv_mulVec, hperp, zero_smul]
  have h1 : 0 ≤ star x' ⬝ᵥ (pureState ψ - X) *ᵥ x' := hPX.dotProduct_mulVec_nonneg x'
  rw [sub_mulVec, hP, zero_sub, dotProduct_neg] at h1
  have h2 : 0 ≤ star x' ⬝ᵥ X *ᵥ x' := hX.dotProduct_mulVec_nonneg x'
  have h3 : star x' ⬝ᵥ X *ᵥ x' = 0 := le_antisymm (neg_nonneg.mp h1) h2
  have h4 : X *ᵥ x' = 0 := hX.dotProduct_mulVec_zero_iff.mp h3
  rw [hx', mulVec_sub, mulVec_smul] at h4
  exact sub_eq_zero.mp h4

theorem pure_face {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (hPX : (pureState ψ - X).PosSemidef) :
    ∃ c : ℂ, X = c • pureState ψ := by
  have hXeq : X = vecMulVec (X *ᵥ ψ) (star ψ) := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, vmv_mulVec]
    exact mulVec_eq_of_le_pure ψ hψ X hX hPX x
  have hH : Xᴴ = X := hX.1
  have hX2 : X = vecMulVec ψ (star (X *ᵥ ψ)) := by
    calc X = Xᴴ := hH.symm
      _ = (vecMulVec (X *ᵥ ψ) (star ψ))ᴴ := by rw [← hXeq]
      _ = vecMulVec ψ (star (X *ᵥ ψ)) := by rw [ct_vmv, star_star]
  have hr : X *ᵥ ψ = (star (X *ᵥ ψ) ⬝ᵥ ψ) • ψ := by
    conv_lhs => rw [hX2]
    rw [vmv_mulVec]
  refine ⟨star (X *ᵥ ψ) ⬝ᵥ ψ, ?_⟩
  rw [pureState]
  conv_lhs => rw [hXeq, hr]
  ext i j
  simp [vecMulVec_apply, mul_assoc]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw R hR
  obtain ⟨ψ, hψ, hpur⟩ := hw
  by_contra hcon
  push_neg at hcon
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = w.evap (pureState ψ) := ⟨_, rfl⟩
  rw [← hσdef] at hpur
  have hPpsd : (pureState ψ).PosSemidef := vmv_psd ψ
  have hσ : σ.PosSemidef := by rw [hσdef]; exact w.pos_pres _ hPpsd
  have htrP : (pureState ψ).trace = 1 := by rw [pureState, tr_vmv]; exact hψ
  have htrσ : σ.trace = 1 := by rw [hσdef, w.trace_pres]; exact htrP
  have hRσ : R σ = pureState ψ := by rw [hσdef]; exact hR _
  obtain ⟨v, hv⟩ := exists_unit_q σ hσ htrσ
  have hστ := schur_psd σ hσ v hv
  obtain ⟨u, hu⟩ : ∃ u, u = σ *ᵥ v := ⟨_, rfl⟩
  rw [← hu] at hστ
  rw [← hu] at hv
  have hτ : (vecMulVec u (star u)).PosSemidef := vmv_psd u
  have hPX : (pureState ψ - R (vecMulVec u (star u))).PosSemidef := by
    rw [← hRσ, ← map_sub]
    exact hcon _ hστ
  obtain ⟨c, hc⟩ := pure_face ψ hψ _ (hcon _ hτ) hPX
  have hinj : Function.Injective R :=
    LinearMap.injective_iff_surjective.mpr fun ρ => ⟨w.evap ρ, hR ρ⟩
  have hτσ : vecMulVec u (star u) = c • σ :=
    hinj (by rw [hc, LinearMap.map_smul, hRσ])
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hτσ
    have h1 : vecMulVec u (star u) *ᵥ v = u := by
      rw [vmv_mulVec, dot_star u v, hv, star_one, one_smul]
    rw [hτσ, zero_mulVec] at h1
    rw [← h1, dotProduct_zero] at hv
    exact zero_ne_one hv
  have hσ' : σ = vecMulVec (c⁻¹ • u) (star u) := by
    have h5 : σ = c⁻¹ • vecMulVec u (star u) := by
      rw [hτσ, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h5]
    ext i j
    simp [vecMulVec_apply, mul_assoc]
  unfold purity at hpur
  rw [hσ', tr_sq_vmv, ← hσ', htrσ] at hpur
  norm_num at hpur

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, fun h => ?_⟩
  obtain ⟨ρ, hρ, hn⟩ := h LinearMap.id (fun ρ => rfl)
  exact hn hρ
