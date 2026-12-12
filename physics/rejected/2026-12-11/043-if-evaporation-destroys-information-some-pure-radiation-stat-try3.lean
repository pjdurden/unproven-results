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

/-- Some pure outgoing state `|φ⟩⟨φ|` is never the result of evaporation,
whatever (positive) state of matter falls in. -/
def Result (w : World) : Prop :=
  ∃ φ : Fin w.n → ℂ, φ ≠ 0 ∧
    ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → w.evap ρ ≠ pureState φ

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem mv {n : ℕ} (a b x : Fin n → ℂ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem psd_nonneg {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) (x : Fin n → ℂ) :
    0 ≤ star x ⬝ᵥ (X *ᵥ x) := by
  first
  | exact hX.2 x
  | exact hX.dotProduct_mulVec_nonneg x

theorem psd_zero_aux {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef)
    (x : Fin n → ℂ) (h : star x ⬝ᵥ (X *ᵥ x) = 0) : X *ᵥ x = 0 := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  set c : Fin m → ℂ := fun j => star (v j) ⬝ᵥ x with hcdef
  have hXx : X *ᵥ x = ∑ j, c j • v j := by
    rw [hv]
    ext i
    simp only [mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.star_apply, hcdef, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hc : ∀ j, star x ⬝ᵥ v j = star (c j) := by
    intro j
    simp only [hcdef, dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e : star x ⬝ᵥ (X *ᵥ x) = ∑ j, c j * star (c j) := by
    rw [hXx]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hc j]
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : ∑ j, c j * star (c j) = 0 := by
    rw [← e]
    exact h
  have hcc : star c ⬝ᵥ c = 0 := by
    calc star c ⬝ᵥ c = ∑ j, c j * star (c j) := by
          simp only [dotProduct, Pi.star_apply]
          exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = 0 := h2
  have hc0 : c = 0 := dotProduct_star_self_eq_zero.mp hcc
  rw [hXx, hc0]
  simp

theorem psd_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) (x : Fin n → ℂ)
    (h : star x ⬝ᵥ (X *ᵥ x) = 0) : X *ᵥ x = 0 :=
  psd_zero_aux hX x h

theorem psd_pure {n : ℕ} (φ : Fin n → ℂ) : (vecMulVec φ (star φ)).PosSemidef := by
  first
  | exact Matrix.posSemidef_vecMulVec_self_star φ
  | (rw [Matrix.posSemidef_iff_eq_sum_vecMulVec]
     exact ⟨1, fun _ => φ, by simp⟩)

theorem trace_pure {n : ℕ} (ψ : Fin n → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    (pureState ψ).trace = 1 := by
  have e : (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
    simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e, h]

theorem tr_sq {n : ℕ} (u v : Fin n → ℂ) :
    (vecMulVec u v * vecMulVec u v).trace = (vecMulVec u v).trace ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tr_sq_smul {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    ((c • vecMulVec u v) * (c • vecMulVec u v)).trace = ((c • vecMulVec u v).trace) ^ 2 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, tr_sq, smul_eq_mul]
  ring

theorem polar {n : ℕ} (u v : Fin n → ℂ) :
    vecMulVec u (star v) = (1/4 : ℂ) • (vecMulVec (u + v) (star (u + v))
      - vecMulVec (u - v) (star (u - v))
      + Complex.I • vecMulVec (u + Complex.I • v) (star (u + Complex.I • v))
      - Complex.I • vecMulVec (u - Complex.I • v) (star (u - Complex.I • v))) := by
  have hI : star Complex.I = -Complex.I := by
    first
    | exact Complex.conj_I
    | simp
  ext a b
  simp only [vecMulVec_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, star_add, star_sub, star_mul',
    smul_eq_mul, hI]
  linear_combination (1/2 : ℂ) * (u a * star (v b) - v a * star (u b)) * Complex.I_sq

theorem mem_of_pure {n : ℕ} (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (h : ∀ w : Fin n → ℂ, vecMulVec w (star w) ∈ S) (M : Matrix (Fin n) (Fin n) ℂ) :
    M ∈ S := by
  have h2 : ∀ u v : Fin n → ℂ, vecMulVec u (star v) ∈ S := by
    intro u v
    rw [polar u v]
    exact S.smul_mem _ (S.sub_mem (S.add_mem (S.sub_mem (h _) (h _)) (S.smul_mem _ (h _)))
      (S.smul_mem _ (h _)))
  have hM : M = ∑ j, vecMulVec (fun i => M i j) (Pi.single j 1) := by
    ext a b
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
  rw [hM]
  refine S.sum_mem (fun j _ => ?_)
  have := h2 (fun i => M i j) (star (Pi.single j 1))
  rwa [star_star] at this

theorem inj_of_hit {n : ℕ} (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hf : ∀ w : Fin n → ℂ, ∃ ρ, f ρ = vecMulVec w (star w)) : Function.Injective f := by
  have hs : Function.Surjective f := by
    intro M
    have hm : M ∈ LinearMap.range f := mem_of_pure (LinearMap.range f) (fun w => by
      obtain ⟨ρ, hρ⟩ := hf w
      exact LinearMap.mem_range.mpr ⟨ρ, hρ⟩) M
    exact LinearMap.mem_range.mp hm
  exact LinearMap.injective_iff_surjective.mpr hs

theorem rank_one_of_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (h : X + Y = vecMulVec ψ (star ψ)) :
    ∃ t : ℂ, X = t • vecMulVec ψ (star ψ) := by
  have step1 : ∀ x, star ψ ⬝ᵥ x = 0 → X *ᵥ x = 0 := by
    intro x hx
    have h0 : (X + Y) *ᵥ x = 0 := by rw [h, mv, hx, zero_smul]
    rw [add_mulVec] at h0
    have h1 : star x ⬝ᵥ (X *ᵥ x) + star x ⬝ᵥ (Y *ᵥ x) = 0 := by
      rw [← dotProduct_add, h0, dotProduct_zero]
    have a0 : 0 ≤ star x ⬝ᵥ (X *ᵥ x) := psd_nonneg hX x
    have b0 : 0 ≤ star x ⬝ᵥ (Y *ᵥ x) := psd_nonneg hY x
    have hq : star x ⬝ᵥ (X *ᵥ x) = 0 := by
      apply le_antisymm ?_ a0
      rw [eq_neg_of_add_eq_zero_left h1]
      exact neg_nonpos.mpr b0
    exact psd_zero hX x hq
  obtain ⟨g, hg⟩ : ∃ g, g = X *ᵥ ψ := ⟨_, rfl⟩
  have step2 : ∀ x, X *ᵥ x = (star ψ ⬝ᵥ x) • g := by
    intro x
    have hx : star ψ ⬝ᵥ (x - (star ψ ⬝ᵥ x) • ψ) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
    have := step1 _ hx
    rw [mulVec_sub, mulVec_smul, ← hg, sub_eq_zero] at this
    exact this
  have hXg : ∀ i j, X i j = star (ψ j) * g i := by
    intro i j
    have h1 := congrFun (step2 (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Pi.single_apply] using h1
  have hXg' : ∀ i j, X i j = ψ i * star (g j) := by
    intro i j
    rw [← hX.isHermitian.apply i j, hXg j i, star_mul', star_star]
  have hXv : X = vecMulVec ψ (star g) := by
    ext i j
    rw [hXg' i j, vecMulVec_apply, Pi.star_apply]
  have hgψ : g = (star g ⬝ᵥ ψ) • ψ := by
    have h2 := hg
    rw [hXv, mv] at h2
    exact h2
  refine ⟨star g ⬝ᵥ ψ, ?_⟩
  ext i j
  have hgi := congrFun hgψ i
  simp only [Pi.smul_apply, smul_eq_mul] at hgi
  rw [hXg i j, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply]
  linear_combination star (ψ j) * hgi

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨ψ, hψ, hlt⟩ := hH
  by_contra hR
  have hR' : ∀ φ : Fin w.n → ℂ, ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ,
      ρ.PosSemidef ∧ w.evap ρ = vecMulVec φ (star φ) := by
    intro φ
    by_cases h0 : φ = 0
    · refine ⟨0, ?_, ?_⟩
      · first
        | exact Matrix.PosSemidef.zero
        | exact posSemidef_zero
      · subst h0
        ext i j
        simp [vecMulVec_apply]
    · by_contra hno
      apply hR
      unfold Result
      exact ⟨φ, h0, fun ρ hρ heq => hno ⟨ρ, hρ, heq⟩⟩
  choose pre hpre_psd hpre using hR'
  have hinj : Function.Injective w.evap := inj_of_hit w.evap (fun φ => ⟨pre φ, hpre φ⟩)
  have hPpsd : (pureState ψ).PosSemidef := psd_pure ψ
  have hσpsd := w.pos_pres _ hPpsd
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hσpsd
  have htr : (w.evap (pureState ψ)).trace = 1 := by
    rw [w.trace_pres]
    exact trace_pure ψ hψ
  have hk : ∃ k, v k ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : w.evap (pureState ψ) = 0 := by
      rw [hv]
      apply Finset.sum_eq_zero
      intro i _
      rw [hall i]
      ext a b
      simp [vecMulVec_apply]
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨k, hk⟩ := hk
  have hβ : (∑ j ∈ Finset.univ.erase k, pre (v j)).PosSemidef := by
    first
    | exact Matrix.posSemidef_sum _ (fun j _ => hpre_psd (v j))
    | exact Matrix.posSemidef_sum (fun j _ => hpre_psd (v j))
  have hαβ : pre (v k) + ∑ j ∈ Finset.univ.erase k, pre (v j) = pureState ψ := by
    apply hinj
    rw [map_add, map_sum]
    simp only [hpre]
    rw [hv]
    exact Finset.add_sum_erase Finset.univ (fun j => vecMulVec (v j) (star (v j)))
      (Finset.mem_univ k)
  obtain ⟨t, ht⟩ := rank_one_of_le (pre (v k)) _ (hpre_psd (v k)) hβ ψ hψ hαβ
  have ht' : pre (v k) = t • pureState ψ := ht
  have hA : vecMulVec (v k) (star (v k)) = t • w.evap (pureState ψ) := by
    rw [← hpre (v k), ht', map_smul]
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hA
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have := congrFun (congrFun hA i) i
    apply hi
    simpa [vecMulVec_apply] using this
  have hσ : w.evap (pureState ψ) = t⁻¹ • vecMulVec (v k) (star (v k)) := by
    rw [hA, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hp : purity (w.evap (pureState ψ)) = 1 := by
    unfold purity
    have h2 : (w.evap (pureState ψ) * w.evap (pureState ψ)).trace
        = (w.evap (pureState ψ)).trace ^ 2 := by
      rw [hσ]
      exact tr_sq_smul _ _ _
    rw [h2, htr]
    simp
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  unfold Result
  rintro ⟨φ, _, hφ⟩
  exact hφ (pureState φ) (psd_pure φ) rfl
