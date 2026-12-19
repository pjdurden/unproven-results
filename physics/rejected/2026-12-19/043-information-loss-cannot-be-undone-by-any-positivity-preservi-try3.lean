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

/-- No positivity-preserving linear decoder acting on the final radiation
recovers the infalling state. -/
def Result (w : World) : Prop :=
  ¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
    ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, R (w.evap ρ) = ρ

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem face_of_pure {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (hPA : (pureState ψ - A).PosSemidef) :
    ∃ c : ℂ, A = c • pureState ψ := by
  have hPu : ∀ u : Fin n → ℂ, pureState ψ *ᵥ u = (star ψ ⬝ᵥ u) • ψ := by
    intro u
    ext i
    have h0 : (pureState ψ *ᵥ u) i = ∑ j, ψ i * star (ψ j) * u j := by
      first
      | rfl
      | simp [pureState, mulVec, dotProduct, vecMulVec_apply]
    rw [h0, Pi.smul_apply, smul_eq_mul]
    have h1 : star ψ ⬝ᵥ u = ∑ j, star (ψ j) * u j := by
      first
      | rfl
      | simp [dotProduct]
    rw [h1, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hperp : ∀ u : Fin n → ℂ, star ψ ⬝ᵥ u = 0 → A *ᵥ u = 0 := by
    intro u hu
    have h1 : 0 ≤ star u ⬝ᵥ ((pureState ψ - A) *ᵥ u) := by
      first
      | exact hPA.dotProduct_mulVec_nonneg u
      | exact hPA.2 u
      | exact (posSemidef_iff_dotProduct_mulVec.mp hPA).2 u
    have h2 : 0 ≤ star u ⬝ᵥ (A *ᵥ u) := by
      first
      | exact hA.dotProduct_mulVec_nonneg u
      | exact hA.2 u
      | exact (posSemidef_iff_dotProduct_mulVec.mp hA).2 u
    rw [sub_mulVec, dotProduct_sub, hPu u, hu, zero_smul, dotProduct_zero, zero_sub] at h1
    have h3 : star u ⬝ᵥ (A *ᵥ u) = 0 := le_antisymm (neg_nonneg.mp h1) h2
    first
    | exact (hA.dotProduct_mulVec_zero_iff u).mp h3
    | exact hA.dotProduct_mulVec_zero_iff.mp h3
  have hAx : ∀ x : Fin n → ℂ, A *ᵥ x = (star ψ ⬝ᵥ x) • (A *ᵥ ψ) := by
    intro x
    have hu : star ψ ⬝ᵥ (x - (star ψ ⬝ᵥ x) • ψ) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
    have h := hperp _ hu
    rw [mulVec_sub, mulVec_smul, sub_eq_zero] at h
    exact h
  have hentry : ∀ i j, A i j = star (ψ j) * (A *ᵥ ψ) i := by
    intro i j
    have h := congrFun (hAx (Pi.single j 1)) i
    have hl : (A *ᵥ Pi.single j 1) i = A i j := by
      first
      | (simp [mulVec, dotProduct, Pi.single_apply]; done)
      | (simp; done)
    have hr : star ψ ⬝ᵥ Pi.single j 1 = star (ψ j) := by
      first
      | (simp [dotProduct, Pi.single_apply]; done)
      | (simp; done)
    rw [hl, Pi.smul_apply, hr, smul_eq_mul] at h
    exact h
  have hsym : ∀ i j, star (ψ j) * (A *ᵥ ψ) i = ψ i * star ((A *ᵥ ψ) j) := by
    intro i j
    rw [← hentry i j, ← hA.isHermitian.apply i j, hentry j i, star_mul', star_star]
  have hψ' : ∑ j, star (ψ j) * ψ j = 1 := by
    first
    | exact hψ
    | simpa only [dotProduct, Pi.star_apply] using hψ
  have hw : ∀ i, (A *ᵥ ψ) i = ψ i * ∑ j, star ((A *ᵥ ψ) j) * ψ j := by
    intro i
    calc (A *ᵥ ψ) i = (∑ j, star (ψ j) * ψ j) * (A *ᵥ ψ) i := by rw [hψ', one_mul]
      _ = ∑ j, (star (ψ j) * (A *ᵥ ψ) i) * ψ j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j, (ψ i * star ((A *ᵥ ψ) j)) * ψ j := by
          exact Finset.sum_congr rfl (fun j _ => by rw [hsym i j])
      _ = ψ i * ∑ j, star ((A *ᵥ ψ) j) * ψ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
  refine ⟨∑ j, star ((A *ᵥ ψ) j) * ψ j, ?_⟩
  ext i j
  rw [hentry i j, hw i]
  simp only [pureState, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply]
  ring

theorem conj_trace {n : ℕ} (U D : Matrix (Fin n) (Fin n) ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [trace_mul_cycle, hU, Matrix.one_mul]

theorem conj_sq {n : ℕ} (U D : Matrix (Fin n) (Fin n) ℂ) (hU : star U * U = 1) :
    (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
  calc (U * D * star U) * (U * D * star U) = U * D * (star U * U) * D * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

theorem rank_one_piece {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef)
    (htr : X.trace = 1) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, Y.PosSemidef ∧ (X - Y).PosSemidef ∧
      (Y * Y).trace = Y.trace ^ 2 ∧ Y.trace ≠ 0 := by
  obtain ⟨U, hU, d, hd, hspec⟩ : ∃ U : Matrix (Fin n) (Fin n) ℂ, star U * U = 1 ∧
      ∃ d : Fin n → ℂ, (∀ i, 0 ≤ d i) ∧ X = U * diagonal d * star U := by
    refine ⟨(hX.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), ?_,
      RCLike.ofReal ∘ hX.1.eigenvalues, ?_, ?_⟩
    · first
      | exact Matrix.mem_unitaryGroup_iff'.mp hX.1.eigenvectorUnitary.2
      | exact Unitary.star_mul_self_of_mem hX.1.eigenvectorUnitary.2
      | exact unitary.star_mul_self_of_mem hX.1.eigenvectorUnitary.2
    · intro i
      have h := hX.eigenvalues_nonneg i
      first
      | exact RCLike.ofReal_nonneg.mpr h
      | exact Complex.zero_le_real.mpr h
      | simpa using h
    · first
      | exact hX.1.spectral_theorem
      | (have h := hX.1.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h)
      | (have h := hX.1.spectral_theorem; simpa [Unitary.conjStarAlgAut_apply] using h)
      | (have h := hX.1.spectral_theorem; simpa using h)
  have htrD : (diagonal d).trace = 1 := by
    rw [← conj_trace U (diagonal d) hU, ← hspec, htr]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [trace_diagonal] at htrD
    simp [hcon] at htrD
  have he : ∀ j, 0 ≤ (Pi.single i (d i) : Fin n → ℂ) j := by
    intro j
    by_cases h : j = i
    · subst h; simp [hd j]
    · simp [h]
  have hf : ∀ j, 0 ≤ (d - Pi.single i (d i) : Fin n → ℂ) j := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h, hd j]
  have hY1 : (U * diagonal (Pi.single i (d i)) * star U).PosSemidef := by
    have h := (posSemidef_diagonal_iff.mpr he).mul_mul_conjTranspose_same U
    first
    | (rw [← Matrix.star_eq_conjTranspose] at h; exact h)
    | simpa [Matrix.star_eq_conjTranspose] using h
  have hXY : X - U * diagonal (Pi.single i (d i)) * star U
      = U * diagonal (d - Pi.single i (d i)) * star U := by
    rw [hspec, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    first
    | rfl
    | (congr 2)
    | simp [Pi.sub_def]
  have hY2 : (X - U * diagonal (Pi.single i (d i)) * star U).PosSemidef := by
    rw [hXY]
    have h := (posSemidef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same U
    first
    | (rw [← Matrix.star_eq_conjTranspose] at h; exact h)
    | simpa [Matrix.star_eq_conjTranspose] using h
  have htrY : (U * diagonal (Pi.single i (d i)) * star U).trace = d i := by
    rw [conj_trace U _ hU, trace_diagonal]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  refine ⟨U * diagonal (Pi.single i (d i)) * star U, hY1, hY2, ?_, ?_⟩
  · rw [conj_sq U _ hU,
      conj_trace U (diagonal (Pi.single i (d i)) * diagonal (Pi.single i (d i))) hU,
      htrY, diagonal_mul_diagonal, trace_diagonal]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [sq]
  · rw [htrY]; exact hi

theorem evap_inv (w : World)
    (R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ)
    (hR : ∀ ρ, R (w.evap ρ) = ρ) : ∀ M, w.evap (R M) = M := by
  have : FiniteDimensional ℂ (Matrix (Fin w.n) (Fin w.n) ℂ) := by
    first
    | infer_instance
    | exact inferInstanceAs (FiniteDimensional ℂ (Fin w.n → Fin w.n → ℂ))
  have hinj : Function.Injective w.evap := by
    intro a b hab
    calc a = R (w.evap a) := (hR a).symm
      _ = R (w.evap b) := by rw [hab]
      _ = b := hR b
  have hsurj : Function.Surjective w.evap := LinearMap.injective_iff_surjective.mp hinj
  intro M
  obtain ⟨N, rfl⟩ := hsurj M
  rw [hR]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨ψ, hψ, hlt⟩ := hH
  unfold Result
  rintro ⟨R, hRpos, hR⟩
  have hinv := evap_inv w R hR
  obtain ⟨X, hXdef⟩ : ∃ X, X = w.evap (pureState ψ) := ⟨_, rfl⟩
  rw [← hXdef] at hlt
  have hP : (pureState ψ).PosSemidef := by
    first
    | exact posSemidef_vecMulVec_self_star ψ
    | (unfold pureState; exact posSemidef_vecMulVec_self_star ψ)
  have hX : X.PosSemidef := by rw [hXdef]; exact w.pos_pres _ hP
  have htrP : (pureState ψ).trace = 1 := by
    have h1 : (pureState ψ).trace = ∑ i, ψ i * star (ψ i) := by
      first
      | rfl
      | simp [pureState, trace, vecMulVec_apply]
    have h2 : ∑ i, star (ψ i) * ψ i = 1 := by
      first
      | exact hψ
      | simpa only [dotProduct, Pi.star_apply] using hψ
    exact h1.trans ((Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans h2)
  have htrX : X.trace = 1 := by rw [hXdef, w.trace_pres, htrP]
  obtain ⟨Y, hY, hXY, hYY, hne⟩ := rank_one_piece X hX htrX
  have h1 : Y + (X - Y) = X := by abel
  have hsum : R Y + R (X - Y) = pureState ψ := by
    rw [← map_add, h1, hXdef, hR]
  have hdiff : pureState ψ - R Y = R (X - Y) := by
    rw [← hsum]; abel
  have hPA : (pureState ψ - R Y).PosSemidef := by
    rw [hdiff]; exact hRpos _ hXY
  obtain ⟨c, hc⟩ := face_of_pure ψ hψ (R Y) (hRpos _ hY) hPA
  have hYc : Y = c • X := by
    calc Y = w.evap (R Y) := (hinv Y).symm
      _ = w.evap (c • pureState ψ) := by rw [hc]
      _ = c • X := by rw [map_smul, hXdef]
  have htrYc : Y.trace = c := by
    rw [hYc, trace_smul, htrX, smul_eq_mul, mul_one]
  have hYY' : (Y * Y).trace = c ^ 2 * (X * X).trace := by
    rw [hYc]
    first
    | (rw [smul_mul_smul_comm, trace_smul, smul_eq_mul, sq])
    | (simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]; ring)
  have hc0 : c ≠ 0 := by rw [← htrYc]; exact hne
  have h2 : c ^ 2 * (X * X).trace = c ^ 2 * 1 := by
    rw [← hYY', hYY, htrYc, mul_one]
  have hT : (X * X).trace = 1 := mul_left_cancel₀ (pow_ne_zero 2 hc0) h2
  unfold purity at hlt
  rw [hT] at hlt
  simp at hlt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  unfold Result
  intro h
  exact h ⟨LinearMap.id, fun _ hρ => hρ, fun _ => rfl⟩
