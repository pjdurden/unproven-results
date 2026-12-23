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

/-- A physical recovery map: linear, positivity preserving, and undoing
evaporation on every input. Trace preservation is not required. -/
def IsRecovery (w : World)
    (R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ) : Prop :=
  (∀ X : Matrix (Fin w.n) (Fin w.n) ℂ, X.PosSemidef → (R X).PosSemidef) ∧
    ∀ ρ, R (w.evap ρ) = ρ

/-- No physical operation can reconstruct the infalling state from the radiation. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ, ¬ IsRecovery w R

-- @@ Proof
open Matrix
open scoped ComplexOrder

theorem psd_herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) :
    A.IsHermitian := by
  first
  | exact h.isHermitian
  | exact h.1
  | exact (posSemidef_iff_dotProduct_mulVec.mp h).1

theorem psd_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef)
    (x : Fin n → ℂ) : 0 ≤ star x ⬝ᵥ A *ᵥ x := by
  first
  | exact (posSemidef_iff_dotProduct_mulVec.mp h).2 x
  | exact h.dotProduct_mulVec_nonneg x
  | exact h.2 x

theorem mk_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hH : A.IsHermitian)
    (hx : ∀ x : Fin n → ℂ, 0 ≤ star x ⬝ᵥ A *ᵥ x) : A.PosSemidef := by
  first
  | exact posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, hx⟩
  | exact ⟨hH, hx⟩

theorem psd_ker {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef)
    (x : Fin n → ℂ) (hx : star x ⬝ᵥ A *ᵥ x = 0) : A *ᵥ x = 0 := by
  first
  | exact (h.dotProduct_mulVec_zero_iff x).mp hx
  | exact (PosSemidef.dotProduct_mulVec_zero_iff h x).mp hx
  | exact (dotProduct_mulVec_zero_iff h x).mp hx
  | exact h.dotProduct_mulVec_zero_iff.mp hx

theorem star_dot_swap {n : ℕ} (a b : Fin n → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by
  first
  | exact star_dotProduct
  | exact star_dotProduct a b
  | simp [dotProduct, mul_comm]

theorem dse {n : ℕ} (v : Fin n → ℂ) : star v ⬝ᵥ v = 0 ↔ v = 0 := by
  first
  | exact dotProduct_star_self_eq_zero
  | exact Matrix.dotProduct_star_self_eq_zero

theorem smv {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i
  first
  | (simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      Finset.mul_sum]
     exact Finset.sum_congr rfl fun j _ => by ring)
  | simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem mvs {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    A *ᵥ (c • x) = c • (A *ᵥ x) := by
  ext i
  first
  | (simp only [mulVec, dotProduct, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
     exact Finset.sum_congr rfl fun j _ => by ring)
  | simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem herm_swap {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} (h : σ.IsHermitian)
    (v x : Fin n → ℂ) : star v ⬝ᵥ σ *ᵥ x = star (star x ⬝ᵥ σ *ᵥ v) := by
  rw [star_dot_swap v (σ *ᵥ x), star_mulVec, (show σᴴ = σ from h), ← dotProduct_mulVec]

theorem vmv_mulVec {n : ℕ} (u v x : Fin n → ℂ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  first
  | (simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
     exact Finset.sum_congr rfl fun j _ => by ring)
  | simp [mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul, mul_comm, mul_left_comm,
      mul_assoc]

theorem trace_vmv {n : ℕ} (u : Fin n → ℂ) : (vecMulVec u (star u)).trace = star u ⬝ᵥ u := by
  first
  | (simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
     exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  | rw [trace_vecMulVec]
  | rw [trace_vecMulVec, dotProduct_comm]
  | simp [Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]

theorem vmv_mul_self {n : ℕ} (u : Fin n → ℂ) :
    vecMulVec u (star u) * vecMulVec u (star u) = (star u ⬝ᵥ u) • vecMulVec u (star u) := by
  ext i k
  first
  | (simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Pi.star_apply, Finset.sum_mul]
     exact Finset.sum_congr rfl fun j _ => by ring)
  | simp [Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.sum_mul, mul_comm,
      mul_left_comm, mul_assoc]

theorem vmv_herm {n : ℕ} (u : Fin n → ℂ) : (vecMulVec u (star u)).IsHermitian := by
  show (vecMulVec u (star u))ᴴ = vecMulVec u (star u)
  ext i j
  simp [vecMulVec_apply, conjTranspose_apply, mul_comm]

theorem vmv_psd {n : ℕ} (u : Fin n → ℂ) : (vecMulVec u (star u)).PosSemidef := by
  first
  | exact posSemidef_vecMulVec_self_star u
  | exact mk_psd (vmv_herm u) (fun x => by
      rw [vmv_mulVec, dotProduct_smul, smul_eq_mul, star_dot_swap u x]
      exact star_mul_self_nonneg _)

theorem nonneg_of_real_mul {b : ℝ} (hb : 0 < b) {z : ℂ} (h : 0 ≤ (b : ℂ) * z) : 0 ≤ z := by
  rw [Complex.le_def] at h ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by nlinarith, ?_⟩
  rcases mul_eq_zero.mp h2.symm with h | h
  · exact absurd h hb.ne'
  · exact h.symm

theorem real_pos_of_nonneg_ne {z : ℂ} (h0 : 0 ≤ z) (hne : z ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ z = (b : ℂ) := by
  obtain ⟨hre, him⟩ := Complex.le_def.mp h0
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← him])
  refine ⟨z.re, lt_of_le_of_ne hre ?_, hz⟩
  intro h
  apply hne
  rw [hz, ← h]
  simp

/-- Cauchy–Schwarz minorant: `⟨v,σv⟩ σ - |σv⟩⟨σv|` is positive semidefinite. -/
theorem cs_minor {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} (hσ : σ.PosSemidef)
    (v : Fin n → ℂ) {b : ℝ} (hb : 0 < b) (hβ : star v ⬝ᵥ σ *ᵥ v = (b : ℂ)) :
    ((b : ℂ) • σ - vecMulVec (σ *ᵥ v) (star (σ *ᵥ v))).PosSemidef := by
  have hH := psd_herm hσ
  have hbs : star (b : ℂ) = (b : ℂ) := by
    first
    | exact Complex.conj_ofReal b
    | simp
  refine mk_psd ?_ ?_
  · have h1 : ((b : ℂ) • σ).IsHermitian := by
      show ((b : ℂ) • σ)ᴴ = (b : ℂ) • σ
      rw [conjTranspose_smul, (show σᴴ = σ from hH), hbs]
    exact h1.sub (vmv_herm _)
  · intro x
    have hvx : star v ⬝ᵥ σ *ᵥ x = star (star x ⬝ᵥ σ *ᵥ v) := herm_swap hH v x
    have hF : star x ⬝ᵥ (((b : ℂ) • σ - vecMulVec (σ *ᵥ v) (star (σ *ᵥ v))) *ᵥ x)
        = (b : ℂ) * (star x ⬝ᵥ σ *ᵥ x)
          - star (star x ⬝ᵥ σ *ᵥ v) * (star x ⬝ᵥ σ *ᵥ v) := by
      rw [sub_mulVec, smv, vmv_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, star_dot_swap (σ *ᵥ v) x]
    rw [hF]
    apply nonneg_of_real_mul hb
    have hy := psd_form hσ ((b : ℂ) • x - star (star x ⬝ᵥ σ *ᵥ v) • v)
    have key : star ((b : ℂ) • x - star (star x ⬝ᵥ σ *ᵥ v) • v) ⬝ᵥ
        σ *ᵥ ((b : ℂ) • x - star (star x ⬝ᵥ σ *ᵥ v) • v)
        = (b : ℂ) * ((b : ℂ) * (star x ⬝ᵥ σ *ᵥ x)
          - star (star x ⬝ᵥ σ *ᵥ v) * (star x ⬝ᵥ σ *ᵥ v)) := by
      simp only [star_sub, star_smul, hbs, star_star, mulVec_sub, mvs,
        dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [hvx, hβ]
      ring
    rw [← key]
    exact hy

/-- Two positive matrices adding up to a multiple of a pure state are each
multiples of that pure state. -/
theorem face_pure {n : ℕ} (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (β : ℂ)
    (M N : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hsum : M + N = β • pureState ψ) :
    M = (star ψ ⬝ᵥ M *ᵥ ψ) • pureState ψ := by
  have hP : ∀ x, pureState ψ *ᵥ x = (star ψ ⬝ᵥ x) • ψ := fun x => vmv_mulVec ψ (star ψ) x
  have kill : ∀ x, star ψ ⬝ᵥ x = 0 → M *ᵥ x = 0 := by
    intro x hx
    have hs : star x ⬝ᵥ M *ᵥ x + star x ⬝ᵥ N *ᵥ x = 0 := by
      rw [← dotProduct_add, ← add_mulVec, hsum, smv, hP, hx, zero_smul,
        smul_zero, dotProduct_zero]
    have h1 := psd_form hM x
    have h2 := psd_form hN x
    have h3 : star x ⬝ᵥ M *ᵥ x ≤ star x ⬝ᵥ M *ᵥ x + star x ⬝ᵥ N *ᵥ x :=
      le_add_of_nonneg_right h2
    rw [hs] at h3
    exact psd_ker hM x (le_antisymm h3 h1)
  have hMH := psd_herm hM
  obtain ⟨r, hr⟩ : ∃ r, r = M *ᵥ ψ - (star ψ ⬝ᵥ M *ᵥ ψ) • ψ := ⟨_, rfl⟩
  have horth : star ψ ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
  have hk : M *ᵥ r = 0 := kill r horth
  have e1 : star r ⬝ᵥ M *ᵥ ψ = 0 := by
    rw [herm_swap hMH r ψ, hk, dotProduct_zero, star_zero]
  have e2 : star r ⬝ᵥ ψ = 0 := by
    rw [star_dot_swap r ψ, horth, star_zero]
  have hrr : star r ⬝ᵥ r = 0 := by
    have h4 : star r ⬝ᵥ r = star r ⬝ᵥ (M *ᵥ ψ - (star ψ ⬝ᵥ M *ᵥ ψ) • ψ) := by
      rw [← hr]
    rw [h4, dotProduct_sub, dotProduct_smul, e1, e2, smul_zero, sub_zero]
  have hMψ : M *ᵥ ψ = (star ψ ⬝ᵥ M *ᵥ ψ) • ψ :=
    sub_eq_zero.mp (hr.symm.trans ((dse r).mp hrr))
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, smv, hP]
  have hx' : star ψ ⬝ᵥ (x - (star ψ ⬝ᵥ x) • ψ) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
  have hkx := kill _ hx'
  rw [mulVec_sub, mvs, hMψ, sub_eq_zero] at hkx
  rw [hkx, smul_smul, smul_smul, mul_comm]

theorem recovery_injective (w : World)
    (R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ)
    (h : ∀ ρ, R (w.evap ρ) = ρ) : Function.Injective R := by
  have hinj : Function.Injective w.evap := fun a b hab => by
    have h5 := congrArg R hab
    rwa [h, h] at h5
  have hsurj : Function.Surjective w.evap := LinearMap.injective_iff_surjective.mp hinj
  intro Y Z hYZ
  obtain ⟨X, rfl⟩ := hsurj Y
  obtain ⟨X', rfl⟩ := hsurj Z
  rw [h, h] at hYZ
  rw [hYZ]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨ψ, hψ, hlt⟩ := hw
  unfold Result
  intro R hR
  unfold IsRecovery at hR
  obtain ⟨hRpos, hinv⟩ := hR
  have hRinj := recovery_injective w R hinv
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = w.evap (pureState ψ) := ⟨_, rfl⟩
  have hσ : σ.PosSemidef := by rw [hσdef]; exact w.pos_pres _ (vmv_psd ψ)
  have hRσ : R σ = pureState ψ := by rw [hσdef]; exact hinv _
  have htrσ : σ.trace = 1 := by
    rw [hσdef, w.trace_pres]
    exact (trace_vmv ψ).trans hψ
  rw [← hσdef] at hlt
  obtain ⟨v, hv⟩ : ∃ v, σ *ᵥ v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : σ = 0 := Matrix.toLin'.injective (LinearMap.ext fun x => by simp [hcon])
    rw [h0, trace_zero] at htrσ
    exact zero_ne_one htrσ
  have hβ0 : 0 ≤ star v ⬝ᵥ σ *ᵥ v := psd_form hσ v
  have hβne : star v ⬝ᵥ σ *ᵥ v ≠ 0 := fun h0 => hv (psd_ker hσ v h0)
  obtain ⟨b, hb, hβ⟩ := real_pos_of_nonneg_ne hβ0 hβne
  obtain ⟨a, haDef⟩ : ∃ a, a = vecMulVec (σ *ᵥ v) (star (σ *ᵥ v)) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (b : ℂ) • σ - a := ⟨_, rfl⟩
  have hapsd : a.PosSemidef := by rw [haDef]; exact vmv_psd _
  have hBpsd : B.PosSemidef := by rw [hBdef, haDef]; exact cs_minor hσ v hb hβ
  have haB : a + B = (b : ℂ) • σ := by rw [hBdef]; abel
  have hsum : R a + R B = (b : ℂ) • pureState ψ := by
    rw [← map_add R a B, haB, map_smul, hRσ]
  have hface := face_pure ψ hψ (b : ℂ) (R a) (R B) (hRpos a hapsd) (hRpos B hBpsd) hsum
  have ha : a = (star ψ ⬝ᵥ R a *ᵥ ψ) • σ := by
    apply hRinj
    rw [map_smul, hRσ]
    exact hface
  have hw0 : star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v) ≠ 0 := fun h => hv ((dse _).mp h)
  have htra : a.trace = star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v) := by rw [haDef]; exact trace_vmv _
  have hc : star ψ ⬝ᵥ R a *ᵥ ψ = star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v) := by
    have h1 := congrArg Matrix.trace ha
    rw [trace_smul, htrσ, smul_eq_mul, mul_one, htra] at h1
    exact h1.symm
  rw [hc] at ha
  have haa : a * a = (star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v)) • a := by
    rw [haDef]; exact vmv_mul_self _
  rw [ha, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul] at haa
  have hss : star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v) * (star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v)) ≠ 0 :=
    mul_ne_zero hw0 hw0
  have hσσ : σ * σ = σ := by
    have h6 := congrArg
      (fun M => (star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v) * (star (σ *ᵥ v) ⬝ᵥ (σ *ᵥ v)))⁻¹ • M) haa
    simp only [smul_smul, inv_mul_cancel₀ hss, one_smul] at h6
    exact h6
  have hpur : purity σ = 1 := by
    unfold purity
    rw [hσσ, htrσ, Complex.one_re]
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  unfold Result IsRecovery
  intro h
  exact h LinearMap.id ⟨fun _ hX => hX, fun _ => rfl⟩
