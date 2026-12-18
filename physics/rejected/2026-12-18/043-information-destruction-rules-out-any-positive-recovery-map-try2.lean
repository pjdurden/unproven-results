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

/-- No positive linear operation recovers the infalling state from the radiation. -/
def Result (w : World) : Prop :=
  ¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
    ∀ ρ, R (w.evap ρ) = ρ

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem psd_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : Fin n → ℂ, 0 ≤ star x ⬝ᵥ (M *ᵥ x) := by
  first
  | exact Matrix.posSemidef_iff_dotProduct_mulVec
  | exact Iff.rfl

theorem cnonneg {z : ℂ} : 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

theorem conjReal (r : ℝ) : star (r : ℂ) = r := by
  first
  | exact Complex.conj_ofReal r
  | simp [Complex.star_def]

theorem smul_mv {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (c • M) *ᵥ x = c • (M *ᵥ x) := by
  first
  | exact Matrix.smul_mulVec c M x
  | exact Matrix.smul_mulVec_assoc c M x
  | (ext i
     simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
       Finset.mul_sum]
     refine Finset.sum_congr rfl fun j _ => ?_
     ring)

theorem conj_dot {n : ℕ} (u v : Fin n → ℂ) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem herm_dot {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.IsHermitian)
    (x y : Fin n → ℂ) : star (σ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ σ *ᵥ y := by
  rw [Matrix.star_mulVec, hσ.eq, Matrix.dotProduct_mulVec]

theorem vmv_mulVec {n : ℕ} (u v y : Fin n → ℂ) : vecMulVec u v *ᵥ y = (v ⬝ᵥ y) • u := by
  first
  | (ext i
     simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
       Finset.sum_mul]
     refine Finset.sum_congr rfl fun j _ => ?_
     ring)
  | (ext i
     simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul, mul_comm,
       mul_left_comm, mul_assoc])

theorem quad_rank1 {n : ℕ} (v x : Fin n → ℂ) :
    star x ⬝ᵥ (vecMulVec v (star v) *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
  rw [vmv_mulVec, dotProduct_smul, smul_eq_mul, conj_dot]
  ring

theorem conjT_vmv {n : ℕ} (u v : Fin n → ℂ) :
    (vecMulVec u (star v))ᴴ = vecMulVec v (star u) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul',
    star_star]
  ring

theorem rank1_herm {n : ℕ} (v : Fin n → ℂ) : (vecMulVec v (star v)).IsHermitian :=
  conjT_vmv v v

theorem rank1_psd {n : ℕ} (v : Fin n → ℂ) : (vecMulVec v (star v)).PosSemidef := by
  rw [psd_iff]
  refine ⟨rank1_herm v, fun x => ?_⟩
  rw [quad_rank1]
  exact star_mul_self_nonneg _

theorem rank1_smul_herm {n : ℕ} (r : ℝ) (v : Fin n → ℂ) :
    ((r : ℂ) • vecMulVec v (star v)).IsHermitian := by
  show ((r : ℂ) • vecMulVec v (star v))ᴴ = (r : ℂ) • vecMulVec v (star v)
  rw [Matrix.conjTranspose_smul, (rank1_herm v).eq, conjReal]

theorem rank1_smul_psd {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (v : Fin n → ℂ) :
    ((r : ℂ) • vecMulVec v (star v)).PosSemidef := by
  rw [psd_iff]
  refine ⟨rank1_smul_herm r v, fun x => ?_⟩
  rw [smul_mv, dotProduct_smul, quad_rank1, smul_eq_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) (star_mul_self_nonneg _)

theorem trace_rank1 {n : ℕ} (v : Fin n → ℂ) :
    (vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem rank1_sq {n : ℕ} (v : Fin n → ℂ) :
    vecMulVec v (star v) * vecMulVec v (star v) = (star v ⬝ᵥ v) • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem smul_vmv {n : ℕ} (c : ℂ) (a b : Fin n → ℂ) :
    vecMulVec (c • a) b = c • vecMulVec a b := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem quad_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    star (Pi.single i (1 : ℂ) : Fin n → ℂ) ⬝ᵥ M *ᵥ Pi.single i 1 = M i i := by
  have hs : star (Pi.single i (1 : ℂ) : Fin n → ℂ) = Pi.single i 1 := by
    ext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [hs]
  first
  | (simp; done)
  | (simp [dotProduct, Matrix.mulVec, Pi.single_apply]; done)

theorem mat_ext {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (h : ∀ y, M *ᵥ y = N *ᵥ y) :
    M = N := by
  first
  | exact Matrix.toLin'.injective (LinearMap.ext fun y => by
      simp only [Matrix.toLin'_apply]
      exact h y)
  | (ext i j
     have := congrFun (h (Pi.single j 1)) i
     simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this)

/-- Schur complement step: below `σ` sits the rank-one piece `a⁻¹ |σx⟩⟨σx|`. -/
theorem schur {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (hσ : σ.PosSemidef) (x : Fin n → ℂ)
    (ar : ℝ) (har : 0 < ar) (hx : star x ⬝ᵥ σ *ᵥ x = (ar : ℂ)) :
    (σ - ((ar⁻¹ : ℝ) : ℂ) • vecMulVec (σ *ᵥ x) (star (σ *ᵥ x))).PosSemidef := by
  obtain ⟨hH, hq⟩ := (psd_iff σ).mp hσ
  rw [psd_iff]
  refine ⟨hH.sub (rank1_smul_herm _ _), fun y => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, smul_mv, dotProduct_smul, quad_rank1,
    herm_dot σ hH x y]
  have hst : star (ar : ℂ) = ar := conjReal ar
  have hyx : star y ⬝ᵥ σ *ᵥ x = star (star x ⬝ᵥ σ *ᵥ y) := by
    rw [conj_dot, herm_dot σ hH y x]
  have key : star ((ar : ℂ) • y - (star x ⬝ᵥ σ *ᵥ y) • x) ⬝ᵥ
      σ *ᵥ ((ar : ℂ) • y - (star x ⬝ᵥ σ *ᵥ y) • x)
      = (ar : ℂ) * ((ar : ℂ) * (star y ⬝ᵥ σ *ᵥ y)
          - star (star x ⬝ᵥ σ *ᵥ y) * (star x ⬝ᵥ σ *ᵥ y)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hyx, hst]
    ring
  have hcs := hq ((ar : ℂ) • y - (star x ⬝ᵥ σ *ᵥ y) • x)
  rw [key] at hcs
  have hpos : (0 : ℂ) ≤ ((ar⁻¹ * ar⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  have hne : (ar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr har.ne'
  have h1 : (ar : ℂ)⁻¹ * ar = 1 := inv_mul_cancel₀ hne
  convert mul_nonneg hpos hcs using 1
  rw [smul_eq_mul]
  push_cast
  linear_combination (-((star y ⬝ᵥ σ *ᵥ y) * (1 + (ar : ℂ)⁻¹ * ar)
    - (ar : ℂ)⁻¹ * (star (star x ⬝ᵥ σ *ᵥ y) * (star x ⬝ᵥ σ *ᵥ y)))) * h1

/-- A positive matrix below a pure state is a multiple of it, written as `|Bψ⟩⟨ψ|`. -/
theorem pure_extreme {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.PosSemidef)
    (hPB : (vecMulVec ψ (star ψ) - B).PosSemidef) :
    B = vecMulVec (B *ᵥ ψ) (star ψ) := by
  apply mat_ext
  intro y
  rw [vmv_mulVec]
  have horth : star ψ ⬝ᵥ (y - (star ψ ⬝ᵥ y) • ψ) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
  have h1 := ((psd_iff B).mp hB).2 (y - (star ψ ⬝ᵥ y) • ψ)
  have h2 := ((psd_iff _).mp hPB).2 (y - (star ψ ⬝ᵥ y) • ψ)
  rw [Matrix.sub_mulVec, dotProduct_sub, quad_rank1, horth, mul_zero, zero_sub] at h2
  have hq0 : star (y - (star ψ ⬝ᵥ y) • ψ) ⬝ᵥ B *ᵥ (y - (star ψ ⬝ᵥ y) • ψ) = 0 :=
    le_antisymm (neg_nonneg.mp h2) h1
  have hker : B *ᵥ (y - (star ψ ⬝ᵥ y) • ψ) = 0 := by
    first
    | exact (hB.dotProduct_mulVec_zero_iff _).mp hq0
    | exact (hB.dotProduct_mulVec_zero_iff).mp hq0
    | exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hB _).mp hq0
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at hker
  exact hker

theorem rank1_prop {n : ℕ} (ψ u : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hH : (vecMulVec u (star ψ)).IsHermitian) :
    vecMulVec u (star ψ) = (star u ⬝ᵥ ψ) • vecMulVec ψ (star ψ) := by
  have h1 : vecMulVec u (star ψ) = vecMulVec ψ (star u) := hH.eq.symm.trans (conjT_vmv u ψ)
  have h2 := congrArg (fun M => M *ᵥ ψ) h1
  simp only [vmv_mulVec, hψ, one_smul] at h2
  rw [← smul_vmv, ← h2]

theorem pure_of_rank1 {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (v : Fin n → ℂ)
    (hσ : σ = s • vecMulVec v (star v)) (htr : σ.trace = 1) : (σ * σ).trace = 1 := by
  rw [hσ, Matrix.trace_smul, trace_rank1, smul_eq_mul] at htr
  rw [hσ]
  first
  | rw [smul_mul_assoc, mul_smul_comm]
  | rw [Matrix.smul_mul, Matrix.mul_smul]
  rw [rank1_sq, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_rank1]
  simp only [smul_eq_mul]
  linear_combination (s * (star v ⬝ᵥ v) + 1) * htr

theorem core {n : ℕ} (E R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hEpos : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → (E ρ).PosSemidef)
    (hEtr : ∀ ρ, (E ρ).trace = ρ.trace)
    (hRpos : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef)
    (hRE : ∀ ρ, R (E ρ) = ρ)
    (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (E (vecMulVec ψ (star ψ)) * E (vecMulVec ψ (star ψ))).trace = 1 := by
  -- step 1: a left inverse is a two-sided inverse
  have hinj : Function.Injective E := fun a b h => by
    have := congrArg R h
    rwa [hRE, hRE] at this
  have hsurj : Function.Surjective E := by
    first
    | exact LinearMap.injective_iff_surjective.mp hinj
    | exact LinearMap.surjective_of_injective hinj
  have hER : ∀ τ, E (R τ) = τ := by
    intro τ
    obtain ⟨ρ, rfl⟩ := hsurj τ
    rw [hRE]
  -- step 2: the radiated state
  obtain ⟨σ, hσdef⟩ : ∃ σ, E (vecMulVec ψ (star ψ)) = σ := ⟨_, rfl⟩
  rw [hσdef]
  have hσpsd : σ.PosSemidef := by
    rw [← hσdef]
    exact hEpos _ (rank1_psd ψ)
  have hσtr : σ.trace = 1 := by
    rw [← hσdef, hEtr, trace_rank1, hψ]
  obtain ⟨hH, hq⟩ := (psd_iff _).mp hσpsd
  -- step 3: a direction with positive weight
  obtain ⟨i, hi⟩ : ∃ i, σ i i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : σ.trace = 0 := by
      first
      | simp [Matrix.trace, hcon]
      | (unfold Matrix.trace; simp [hcon])
    rw [hσtr] at h0
    exact one_ne_zero h0
  obtain ⟨x, hqx⟩ : ∃ x : Fin n → ℂ, star x ⬝ᵥ σ *ᵥ x = σ i i := ⟨_, quad_single σ i⟩
  have hnn : 0 ≤ σ i i := by
    rw [← hqx]
    exact hq x
  obtain ⟨hre, him⟩ := cnonneg.mp hnn
  have hval : σ i i = ((σ i i).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have har : 0 < (σ i i).re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact (hi (by rw [hval, ← h, Complex.ofReal_zero])).elim
  obtain ⟨ar, har', hxar⟩ : ∃ ar : ℝ, 0 < ar ∧ star x ⬝ᵥ σ *ᵥ x = (ar : ℂ) :=
    ⟨_, har, hqx.trans hval⟩
  -- step 4: rank-one piece below σ
  have hS := schur σ hσpsd x ar har' hxar
  have hB := rank1_smul_psd ar⁻¹ (inv_nonneg.mpr har'.le) (σ *ᵥ x)
  -- step 5: push through R
  have h1 := hRpos _ hB
  have h2 := hRpos _ hS
  have hRσ : R σ = vecMulVec ψ (star ψ) := by
    rw [← hσdef, hRE]
  rw [map_sub, hRσ] at h2
  -- step 6: extremality of the pure state
  have hext := pure_extreme ψ hψ _ h1 h2
  have hRH := ((psd_iff _).mp h1).1
  rw [hext] at hRH
  have hRB := hext.trans (rank1_prop ψ _ hψ hRH)
  -- step 7: pull back with E
  have hpull := hER (((ar⁻¹ : ℝ) : ℂ) • vecMulVec (σ *ᵥ x) (star (σ *ᵥ x)))
  first
  | rw [hRB, map_smul, hσdef] at hpull
  | rw [hRB, LinearMap.map_smul, hσdef] at hpull
  obtain ⟨c, hcB⟩ : ∃ c : ℂ,
      c • σ = ((ar⁻¹ : ℝ) : ℂ) • vecMulVec (σ *ᵥ x) (star (σ *ᵥ x)) := ⟨_, hpull⟩
  have hne : (ar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr har'.ne'
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hcB
    have h := congrArg (fun M => star x ⬝ᵥ M *ᵥ x) hcB
    simp only [Matrix.zero_mulVec, dotProduct_zero, smul_mv, dotProduct_smul,
      quad_rank1, herm_dot σ hH x x, hxar, smul_eq_mul] at h
    rw [conjReal] at h
    push_cast at h
    have h3 : (ar : ℂ)⁻¹ * ((ar : ℂ) * ar) = (ar : ℂ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [h3] at h
    exact hne h.symm
  have hσeq : σ = (c⁻¹ * ((ar⁻¹ : ℝ) : ℂ)) • vecMulVec (σ *ᵥ x) (star (σ *ᵥ x)) := by
    rw [← smul_smul, ← hcB, smul_smul, inv_mul_cancel₀ hc, one_smul]
  -- step 8: a rank-one state is pure
  exact pure_of_rank1 σ _ _ hσeq hσtr

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  unfold Result
  rintro ⟨R, hRpos, hRE⟩
  have h := core w.evap R w.pos_pres w.trace_pres hRpos hRE ψ hψ
  have hp : purity (w.evap (pureState ψ)) = 1 := by
    unfold purity
    show (w.evap (vecMulVec ψ (star ψ)) * w.evap (vecMulVec ψ (star ψ))).trace.re = 1
    rw [h]
    simp
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  unfold Result
  intro h
  exact h ⟨LinearMap.id, fun ρ hρ => hρ, fun ρ => rfl⟩
