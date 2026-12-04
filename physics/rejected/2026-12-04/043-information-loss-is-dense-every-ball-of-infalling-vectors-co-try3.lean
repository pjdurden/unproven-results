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

/-- Every open ball of vectors in the asymptotic Hilbert space contains a vector `φ`
whose pure state `|φ⟩⟨φ|` is evaporated into radiation that is not pure: its purity
differs from `(⟨φ|φ⟩)²`, the purity of any pure state with the same trace. -/
def Result (w : World) : Prop :=
  ∀ (φ₀ : Fin w.n → ℂ) (ε : ℝ), 0 < ε →
    ∃ φ : Fin w.n → ℂ, dist φ φ₀ < ε ∧
      purity (w.evap (pureState φ)) ≠ (star φ ⬝ᵥ φ).re ^ 2

-- @@ Proof
open Matrix

/-- Matrix unit `E_kl`. -/
def unitMat {m : ℕ} (k l : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => if a = k ∧ b = l then (1 : ℂ) else 0

/-- Purity defect of the radiation produced from the (unnormalised) pure state `φ`. -/
def lossGap (w : World) (φ : Fin w.n → ℂ) : ℝ :=
  purity (w.evap (pureState φ)) - (star φ ⬝ᵥ φ).re ^ 2

lemma pure_decomp {m : ℕ} (φ : Fin m → ℂ) :
    pureState φ = ∑ k, ∑ l, (φ k * star (φ l)) • unitMat k l := by
  ext a b
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp [unitMat, pureState, vecMulVec_apply]
    · intro l _ hl
      simp [unitMat, hl.symm]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro k _ hk
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro l _
    simp [unitMat, hk.symm]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma evap_pure_entry (w : World) (φ : Fin w.n → ℂ) (i j : Fin w.n) :
    (w.evap (pureState φ)) i j
      = ∑ k, ∑ l, φ k * star (φ l) * (w.evap (unitMat k l)) i j := by
  rw [pure_decomp φ]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

lemma an_coord {m : ℕ} (i : Fin m) (x : Fin m → ℂ) :
    AnalyticAt ℝ (fun y : Fin m → ℂ => y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).analyticAt x

lemma an_conj {m : ℕ} (i : Fin m) (x : Fin m → ℂ) :
    AnalyticAt ℝ (fun y : Fin m → ℂ => star (y i)) x := by
  have h : AnalyticAt ℝ
      (fun y : Fin m → ℂ => ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (y i)) x :=
    AnalyticAt.comp (g := ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ))
      (f := fun y : Fin m → ℂ => y i)
      (((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).analyticAt _) (an_coord i x)
  first
  | exact h
  | simpa using h
  | (convert h using 2; simp)

lemma an_re {m : ℕ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (f y).re) x := by
  have h := (Complex.reCLM.analyticAt (f x)).comp hf
  exact h

lemma an_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ)
    (x : Fin m → ℂ) (h : ∀ i, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  have e : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    funext y
    simp [Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction f (fun g => AnalyticAt ℝ g x)
    (fun a b ha hb => ha.add hb) analyticAt_const (fun i _ => h i)

lemma an_entry (w : World) (i j : Fin w.n) (x : Fin w.n → ℂ) :
    AnalyticAt ℝ (fun φ : Fin w.n → ℂ => (w.evap (pureState φ)) i j) x := by
  have h2 : AnalyticAt ℝ (fun φ : Fin w.n → ℂ =>
      ∑ k, ∑ l, φ k * star (φ l) * (w.evap (unitMat k l)) i j) x := by
    apply an_sum
    intro k
    apply an_sum
    intro l
    exact ((an_coord k x).mul (an_conj l x)).mul analyticAt_const
  have h : (fun φ : Fin w.n → ℂ => (w.evap (pureState φ)) i j)
      = (fun φ : Fin w.n → ℂ =>
          ∑ k, ∑ l, φ k * star (φ l) * (w.evap (unitMat k l)) i j) :=
    funext fun φ => evap_pure_entry w φ i j
  rw [h]
  exact h2

lemma an_G (w : World) (x : Fin w.n → ℂ) : AnalyticAt ℝ (lossGap w) x := by
  have h1 : AnalyticAt ℝ (fun φ : Fin w.n → ℂ =>
      ∑ i, ∑ j, (w.evap (pureState φ)) i j * (w.evap (pureState φ)) j i) x := by
    apply an_sum
    intro i
    apply an_sum
    intro j
    exact (an_entry w i j x).mul (an_entry w j i x)
  have h2 : AnalyticAt ℝ (fun φ : Fin w.n → ℂ => ∑ i, star (φ i) * φ i) x := by
    apply an_sum
    intro i
    exact (an_conj i x).mul (an_coord i x)
  have h3 := (an_re h1).sub ((an_re h2).pow 2)
  have e : lossGap w = fun φ : Fin w.n → ℂ =>
      (∑ i, ∑ j, (w.evap (pureState φ)) i j * (w.evap (pureState φ)) j i).re
        - ((∑ i, star (φ i) * φ i).re) ^ 2 := by
    funext φ
    rfl
  rw [e]
  exact h3

lemma purity_pure_one (φ : Fin 1 → ℂ) :
    purity (pureState φ) = (star φ ⬝ᵥ φ).re ^ 2 := by
  have hz : φ 0 * star (φ 0) = ((Complex.normSq (φ 0) : ℝ) : ℂ) :=
    Complex.mul_conj (φ 0)
  have hz' : star (φ 0) * φ 0 = ((Complex.normSq (φ 0) : ℝ) : ℂ) := by
    rw [mul_comm]
    exact hz
  have hp : purity (pureState φ) = (φ 0 * star (φ 0) * (φ 0 * star (φ 0))).re := by
    show (∑ i : Fin 1, ∑ j : Fin 1, (φ i * star (φ j)) * (φ j * star (φ i))).re = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hd : star φ ⬝ᵥ φ = star (φ 0) * φ 0 := by
    show ∑ i : Fin 1, star (φ i) * φ i = _
    rw [Fin.sum_univ_one]
  rw [hp, hd, hz, hz', ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH φ₀ ε hε
  obtain ⟨ψ, hψ, hlt⟩ := hH
  by_contra hcon
  have hcon' : ∀ φ : Fin w.n → ℂ, dist φ φ₀ < ε →
      purity (w.evap (pureState φ)) = (star φ ⬝ᵥ φ).re ^ 2 := by
    intro φ hφ
    by_contra hne
    exact hcon ⟨φ, hφ, hne⟩
  have hev : lossGap w =ᶠ[nhds φ₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds φ₀ hε] with φ hφ
    have h := hcon' φ (Metric.mem_ball.mp hφ)
    show purity (w.evap (pureState φ)) - (star φ ⬝ᵥ φ).re ^ 2 = 0
    rw [h, sub_self]
  have hzero : Set.EqOn (lossGap w) 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun y _ => an_G w y) isPreconnected_univ (Set.mem_univ φ₀) hev
  have h0 : lossGap w ψ = 0 := hzero (Set.mem_univ ψ)
  have h1 : lossGap w ψ = purity (w.evap (pureState ψ)) - 1 := by
    show purity (w.evap (pureState ψ)) - (star ψ ⬝ᵥ ψ).re ^ 2 = _
    rw [hψ]
    simp
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨unitaryWorld, ?_⟩
  intro h
  obtain ⟨φ, -, hne⟩ := h 0 1 one_pos
  exact hne (purity_pure_one φ)
