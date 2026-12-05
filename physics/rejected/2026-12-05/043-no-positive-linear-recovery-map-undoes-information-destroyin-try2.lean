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

/-- Irreversibility of evaporation: no recovery operation on the radiation that is
linear and maps positive semidefinite operators to positive semidefinite operators
(a much weaker requirement than being a quantum channel) undoes the evaporation map. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) →
    ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, R (w.evap ρ) ≠ ρ

-- @@ Proof
open Matrix
open scoped ComplexOrder

lemma psd_quad_nonneg {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef)
    (v : Fin n → ℂ) : 0 ≤ star v ⬝ᵥ (X *ᵥ v) := by
  first
  | exact hX.2 v
  | exact hX.dotProduct_mulVec_nonneg v

lemma psd_herm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    X.IsHermitian := by
  first
  | exact hX.isHermitian
  | exact hX.1

lemma psd_ker {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) (v : Fin n → ℂ)
    (h : star v ⬝ᵥ (X *ᵥ v) = 0) : X *ᵥ v = 0 := by
  first
  | exact (hX.dotProduct_mulVec_zero_iff v).mp h
  | exact hX.dotProduct_mulVec_zero_iff.mp h

lemma ctm_psd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) : (Cᴴ * C).PosSemidef := by
  first
  | exact posSemidef_conjTranspose_mul_self C
  | exact PosSemidef.conjTranspose_mul_self C

lemma cmc_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (B : Matrix (Fin n) (Fin n) ℂ) : (Bᴴ * A * B).PosSemidef := by
  first
  | exact hA.conjTranspose_mul_mul_same B
  | exact PosSemidef.conjTranspose_mul_mul_same hA B
  | simpa [Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same Bᴴ

lemma pure_mulVec {n : ℕ} (ψ v : Fin n → ℂ) (i : Fin n) :
    (pureState ψ *ᵥ v) i = ψ i * (star ψ ⬝ᵥ v) := by
  simp only [pureState, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma pure_psd {n : ℕ} (ψ : Fin n → ℂ) : (pureState ψ).PosSemidef := by
  have h : pureState ψ = (Matrix.of fun (_ : Fin 1) (j : Fin n) => star (ψ j))ᴴ *
      Matrix.of fun (_ : Fin 1) (j : Fin n) => star (ψ j) := by
    ext i j
    simp [pureState, Matrix.mul_apply, vecMulVec_apply]
  rw [h]
  exact ctm_psd _

/-- A pure state is an extreme ray of the positive cone. -/
lemma extremal {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : X + Y = pureState ψ) : ∃ c : ℂ, X = c • pureState ψ := by
  have hker : ∀ v : Fin n → ℂ, star ψ ⬝ᵥ v = 0 → X *ᵥ v = 0 := by
    intro v hv
    have hP : pureState ψ *ᵥ v = 0 := by
      funext i
      simp [pure_mulVec, hv]
    have hsum : star v ⬝ᵥ (X *ᵥ v) + star v ⬝ᵥ (Y *ᵥ v) = 0 := by
      rw [← dotProduct_add, ← add_mulVec, h, hP, dotProduct_zero]
    have ha := psd_quad_nonneg hX v
    have hb := psd_quad_nonneg hY v
    have hzero : star v ⬝ᵥ (X *ᵥ v) = 0 := by
      have he : star v ⬝ᵥ (X *ᵥ v) = -(star v ⬝ᵥ (Y *ᵥ v)) := by
        linear_combination hsum
      refine le_antisymm ?_ ha
      rw [he]
      exact neg_nonpos.mpr hb
    exact psd_ker hX v hzero
  have hcol : ∀ x : Fin n → ℂ, X *ᵥ x = (star ψ ⬝ᵥ x) • (X *ᵥ ψ) := by
    intro x
    have hv : star ψ ⬝ᵥ (x - (star ψ ⬝ᵥ x) • ψ) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
    have := hker _ hv
    rw [mulVec_sub, mulVec_smul, sub_eq_zero] at this
    exact this
  have hent : ∀ i j, X i j = star (ψ j) * (X *ᵥ ψ) i := by
    intro i j
    have h1 := congrFun (hcol (Pi.single j (1 : ℂ))) i
    have h2 : (X *ᵥ Pi.single j (1 : ℂ)) i = X i j := by
      simp [mulVec, dotProduct, Pi.single_apply]
    have h3 : star ψ ⬝ᵥ (Pi.single j (1 : ℂ)) = star (ψ j) := by
      simp [dotProduct, Pi.single_apply]
    rw [h2, h3] at h1
    simpa using h1
  have hH := psd_herm hX
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ∑ j, star ((X *ᵥ ψ) j) * ψ j := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hsym : ∀ i j, star (ψ j) * (X *ᵥ ψ) i = ψ i * star ((X *ᵥ ψ) j) := by
    intro i j
    rw [← hent i j, ← hH.apply i j, hent j i, star_mul', star_star]
  have hwψ : ∀ i, (X *ᵥ ψ) i = c * ψ i := by
    intro i
    calc (X *ᵥ ψ) i = (X *ᵥ ψ) i * (star ψ ⬝ᵥ ψ) := by rw [hψ, mul_one]
      _ = ∑ j, star (ψ j) * (X *ᵥ ψ) i * ψ j := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
      _ = ∑ j, ψ i * star ((X *ᵥ ψ) j) * ψ j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hsym i j]
      _ = c * ψ i := by
          rw [hc, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
  ext i j
  rw [hent i j, hwψ i]
  simp only [Matrix.smul_apply, pureState, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- Projector onto the `i`-th basis vector. -/
def proj {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℂ := diagonal (Pi.single i 1)

lemma proj_sandwich {n : ℕ} (i : Fin n) (X : Matrix (Fin n) (Fin n) ℂ) :
    proj i * X * proj i = X i i • proj i := by
  ext a b
  simp only [proj, diagonal_mul, mul_diagonal, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hab : a = b <;>
    simp_all [Pi.single_apply]

lemma proj_herm {n : ℕ} (i : Fin n) : (proj i)ᴴ = proj i := by
  ext a b
  simp only [proj, conjTranspose_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = i <;> simp [ha, Pi.single_apply]
  · simp [hab, Ne.symm hab]

lemma proj_ii {n : ℕ} (i : Fin n) : proj i i i = 1 := by
  simp [proj]

lemma proj_idem {n : ℕ} (i : Fin n) : proj i * proj i = proj i := by
  rw [proj, diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h, Pi.single_apply]

lemma proj_trace {n : ℕ} (i : Fin n) : (proj i).trace = 1 := by
  rw [proj, trace_diagonal]
  first
  | simp
  | (rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hHyp
  obtain ⟨ψ, hψ, hpur⟩ := hHyp
  intro R hR
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  have hinj : Function.Injective w.evap := by
    intro a b hab
    have := congrArg R hab
    rwa [hcon a, hcon b] at this
  have hsurj : Function.Surjective w.evap := by
    first
    | exact LinearMap.injective_iff_surjective.mp hinj
    | exact LinearMap.surjective_of_injective hinj
  have htrP : (pureState ψ).trace = 1 := by
    rw [← hψ]
    simp only [pureState, trace, diag, vecMulVec_apply, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  obtain ⟨M, hM⟩ : ∃ M, M = w.evap (pureState ψ) := ⟨_, rfl⟩
  have htrM : M.trace = 1 := by rw [hM, w.trace_pres, htrP]
  have hσpsd : M.PosSemidef := by rw [hM]; exact w.pos_pres _ (pure_psd ψ)
  have hRM : R M = pureState ψ := by rw [hM]; exact hcon _
  have hMH : Mᴴ = M := by
    first
    | exact (psd_herm hσpsd).eq
    | exact psd_herm hσpsd
  have htrsum : ∑ j, M j j = 1 := by rw [← htrM]; rfl
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [htrsum]; exact one_ne_zero : ∑ j, M j j ≠ 0)
  obtain ⟨s, hs⟩ : ∃ s, s = M i i := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by rw [hs]; exact hi
  have hsstar : star s = s := by rw [hs]; exact (psd_herm hσpsd).apply i i
  have hsinv : star s⁻¹ = s⁻¹ := by
    first
    | rw [star_inv₀, hsstar]
    | rw [star_inv', hsstar]
    | simp [hsstar]
  have hEME : proj i * M * proj i = s • proj i := by rw [hs]; exact proj_sandwich i M
  obtain ⟨K, hK⟩ : ∃ K, K = s⁻¹ • (proj i * M) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = s⁻¹ • (M * proj i * M) := ⟨_, rfl⟩
  have hKH : Kᴴ = s⁻¹ • (M * proj i) := by
    rw [hK, conjTranspose_smul, conjTranspose_mul, hMH, proj_herm, hsinv]
  have hKM : Kᴴ * M = T := by rw [hKH, smul_mul_assoc, hT]
  have hMK : M * K = T := by rw [hK, mul_smul_comm, ← Matrix.mul_assoc, hT]
  have e2 : M * proj i * M * (proj i * M) = s • (M * proj i * M) := by
    calc M * proj i * M * (proj i * M) = M * (proj i * M * proj i) * M := by
          simp only [Matrix.mul_assoc]
      _ = s • (M * proj i * M) := by rw [hEME, mul_smul_comm, smul_mul_assoc]
  have hinv : s⁻¹ * s⁻¹ * s = s⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hKMK : Kᴴ * M * K = T := by
    rw [hKM, hT, hK, smul_mul_assoc, mul_smul_comm, smul_smul, e2, smul_smul, hinv]
  have hTpsd : T.PosSemidef := by rw [← hKMK]; exact cmc_psd hσpsd K
  have hrest : (M - T).PosSemidef := by
    have hG : (1 - K)ᴴ * M * (1 - K) = M - T := by
      rw [conjTranspose_sub, conjTranspose_one]
      have e : (1 - Kᴴ) * M * (1 - K) = M - Kᴴ * M - M * K + Kᴴ * M * K := by
        noncomm_ring
      rw [e, hKMK, hKM, hMK]
      abel
    rw [← hG]
    exact cmc_psd hσpsd _
  have hsum : R T + R (M - T) = pureState ψ := by
    rw [← map_add, show T + (M - T) = M by abel]
    exact hRM
  obtain ⟨c, hc⟩ := extremal ψ hψ _ _ (hR _ hTpsd) (hR _ hrest) hsum
  obtain ⟨A, hA⟩ := hsurj T
  have hAeq : A = c • pureState ψ := by
    rw [← hc, ← hA, hcon]
  have hTc : T = c • M := by rw [← hA, hAeq, map_smul, hM]
  have hTii : T i i = s := by
    have h1 := proj_sandwich i T
    have e1 : proj i * (M * proj i * M) * proj i = proj i * M * proj i * M * proj i := by
      simp only [Matrix.mul_assoc]
    have h2 : proj i * T * proj i = s • proj i := by
      rw [hT, mul_smul_comm, smul_mul_assoc, e1, hEME, smul_mul_assoc, smul_mul_assoc, hEME,
        smul_smul, smul_smul, inv_mul_cancel₀ hs0, one_mul]
    have h3 := congrArg (fun Z => Z i i) (h1.symm.trans h2)
    simp only [Matrix.smul_apply, proj_ii, smul_eq_mul, mul_one] at h3
    exact h3
  have hc1 : c = 1 := by
    have h4 := congrArg (fun Z => Z i i) hTc
    simp only [Matrix.smul_apply, smul_eq_mul] at h4
    rw [hTii, ← hs] at h4
    have h5 : (c - 1) * s = 0 := by linear_combination -h4
    rcases mul_eq_zero.mp h5 with h | h
    · linear_combination h
    · exact absurd h hs0
  have hTM : T = M := by rw [hTc, hc1, one_smul]
  have hMdef : M = s⁻¹ • (M * proj i * M) := by rw [← hT, hTM]
  have hMEM : M * proj i * M = s • M := by
    conv_rhs => rw [hMdef]
    rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hsq : M * M = (s⁻¹ * (M * M) i i) • M := by
    calc M * M = (s⁻¹ • (M * proj i * M)) * (s⁻¹ • (M * proj i * M)) := by rw [← hMdef]
      _ = (s⁻¹ * s⁻¹) • (M * (proj i * (M * M) * proj i) * M) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          simp only [Matrix.mul_assoc]
      _ = (s⁻¹ * s⁻¹ * (M * M) i i) • (M * proj i * M) := by
          rw [proj_sandwich, mul_smul_comm, smul_mul_assoc, smul_smul]
      _ = (s⁻¹ * (M * M) i i) • M := by
          rw [hMEM, smul_smul]
          congr 1
          calc s⁻¹ * s⁻¹ * (M * M) i i * s = s⁻¹ * (M * M) i i * (s⁻¹ * s) := by ring
            _ = s⁻¹ * (M * M) i i := by rw [inv_mul_cancel₀ hs0, mul_one]
  have htrMEM : (M * proj i * M).trace = (M * M) i i := by
    calc (M * proj i * M).trace = (M * (M * proj i)).trace := trace_mul_comm (M * proj i) M
      _ = (M * M * proj i * proj i).trace := by
          rw [Matrix.mul_assoc (M * M) (proj i) (proj i), proj_idem, Matrix.mul_assoc]
      _ = (proj i * (M * M * proj i)).trace := trace_mul_comm _ _
      _ = (proj i * (M * M) * proj i).trace := by simp only [Matrix.mul_assoc]
      _ = (M * M) i i := by rw [proj_sandwich, trace_smul, proj_trace, smul_eq_mul, mul_one]
  have htrl : M.trace = s⁻¹ * (M * M) i i := by
    conv_lhs => rw [hMdef]
    rw [trace_smul, htrMEM, smul_eq_mul]
  have hl : s⁻¹ * (M * M) i i = 1 := by rw [← htrl, htrM]
  have hidem : M * M = M := by rw [hsq, hl, one_smul]
  rw [← hM] at hpur
  unfold purity at hpur
  rw [hidem, htrM, Complex.one_re] at hpur
  exact lt_irrefl _ hpur

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  unfold Result at h
  obtain ⟨ρ, hρ⟩ := h LinearMap.id (fun ρ hρ => hρ)
  exact hρ rfl
