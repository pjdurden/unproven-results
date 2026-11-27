-- @@ Hyp
open scoped ComplexOrder
open scoped Matrix

/-
  Model.  Closed-universe states are prepared by the gravitational path integral,
  for example Euclidean preparations with different matter insertions. They are
  labelled by `a : ℕ`. The path integral fixes each prepared state completely, phase
  included, so there is no basis choice. Following Harlow–Usatyuk–Zhao, the
  nonperturbative Hilbert space is the span of all such prepared states modulo null
  states of the nonperturbative inner product `G`. Its dimension is the supremum of
  the ranks of the Gram matrices of all finite families of preparations. The
  dimension of the real span of the prepared states is the supremum of the ranks of
  the real Gram matrices `Re G` (the realified inner product). A global phase of all
  states leaves both unchanged, so both notions are basis- and phase-invariant.
-/

/-- Gram matrix of a kernel on a finite family of preparations. -/
def prepGram (K : ℕ → ℕ → ℂ) {k : ℕ} (f : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => K (f i) (f j)

/-- Real Gram matrix (realified inner product `Re K`) of a finite family. -/
def prepReGram (K : ℕ → ℕ → ℂ) {k : ℕ} (f : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (K (f i) (f j)).re

structure World : Type where
  /-- perturbative (semiclassical, QFT on the background) inner product of preparations -/
  pert : ℕ → ℕ → ℂ
  /-- perturbatively the closed universe has infinitely many independent states -/
  pert_indep : ∀ k : ℕ, ∃ f : Fin k → ℕ, Function.Injective f ∧ (prepGram pert f).PosDef
  /-- nonperturbative inner product from the full gravitational path integral
      (including spacetime wormholes) -/
  G : ℕ → ℕ → ℂ
  /-- the gravitational path integral gives a positive semidefinite Hermitian
      inner product on every finite family of prepared states -/
  G_psd : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram G f).PosSemidef

/-- Harlow–Usatyuk–Zhao: the nonperturbative Hilbert space of the closed universe is
  one-dimensional and real.
  (i)   it is nonzero: some prepared state has nonzero norm;
  (ii)  it has complex dimension ≤ 1: every finite family of states has Gram rank ≤ 1;
  (iii) it is real: the real span of all prepared states is (at most) one-dimensional,
        i.e. every state is a real multiple of a single state. -/
def Hypothesis (w : World) : Prop :=
  (∃ a, w.G a a ≠ 0) ∧
  (∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.G f).rank ≤ 1) ∧
  (∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1)

/-! Witness machinery: finite-feature kernels. -/

def featKernel {r : ℕ} (v : ℕ → Fin r → ℂ) : ℕ → ℕ → ℂ :=
  fun a b => ∑ m, v a m * star (v b m)

def featMat {r k : ℕ} (v : ℕ → Fin r → ℂ) (f : Fin k → ℕ) : Matrix (Fin k) (Fin r) ℂ :=
  Matrix.of fun i m => v (f i) m

theorem prepGram_featKernel {r k : ℕ} (v : ℕ → Fin r → ℂ) (f : Fin k → ℕ) :
    prepGram (featKernel v) f = featMat v f * Matrix.conjTranspose (featMat v f) := by
  ext i j
  first
  | simp [prepGram, featKernel, featMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  | rfl

theorem featKernel_psd {r k : ℕ} (v : ℕ → Fin r → ℂ) (f : Fin k → ℕ) :
    (prepGram (featKernel v) f).PosSemidef := by
  rw [prepGram_featKernel]
  first
  | exact Matrix.posSemidef_self_mul_conjTranspose _
  | exact Matrix.PosSemidef.self_mul_conjTranspose _

theorem featKernel_rank {r k : ℕ} (v : ℕ → Fin r → ℂ) (f : Fin k → ℕ) :
    (prepGram (featKernel v) f).rank ≤ r := by
  rw [prepGram_featKernel]
  first
  | exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  | exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

/-- Kronecker perturbative inner product: distinct preparations are orthonormal. -/
def deltaK : ℕ → ℕ → ℂ := fun a b => if a = b then 1 else 0

theorem deltaK_indep : ∀ k : ℕ, ∃ f : Fin k → ℕ,
    Function.Injective f ∧ (prepGram deltaK f).PosDef := by
  intro k
  refine ⟨Fin.val, Fin.val_injective, ?_⟩
  have e : prepGram deltaK (Fin.val : Fin k → ℕ) = 1 := by
    ext i j
    simp [prepGram, deltaK, Matrix.one_apply, Fin.val_inj]
  rw [e]
  first
  | exact Matrix.PosDef.one
  | exact Matrix.posDef_one

/-- all states proportional to one real state -/
def oneVec : ℕ → Fin 1 → ℂ := fun _ _ => 1

/-- one-dimensional but not real: state 0 and the other states differ by a factor `i` -/
def phaseVec : ℕ → Fin 1 → ℂ := fun a _ => if a = 0 then 1 else Complex.I

/-- A world where the path integral collapses everything onto one real state. -/
theorem sat : ∃ w, Hypothesis w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel oneVec, fun k f => featKernel_psd oneVec f⟩,
    ⟨0, ?_⟩, fun k f => featKernel_rank oneVec f, ?_⟩
  · simp [featKernel, oneVec]
  · intro k f
    have e : prepReGram (featKernel oneVec) f =
        (Matrix.of fun (_ : Fin k) (_ : Fin 1) => (1 : ℝ)) *
          (Matrix.of fun (_ : Fin 1) (_ : Fin k) => (1 : ℝ)) := by
      ext i j
      simp [prepReGram, featKernel, oneVec, Matrix.mul_apply]
    rw [e]
    first
    | exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    | exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

/-- A world whose nonperturbative space is complex one-dimensional but not real:
  two prepared states differ by the phase `i`, so their real span is two-dimensional. -/
theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  rintro ⟨-, -, hre⟩
  have h := hre 2 ![0, 1]
  have e : prepReGram (featKernel phaseVec) (![0, 1] : Fin 2 → ℕ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prepReGram, featKernel, phaseVec, Complex.I_re]
  rw [e, Matrix.rank_one] at h
  simp at h

-- @@ Stmt
open scoped ComplexOrder
open scoped Matrix

/-- The wormhole (nonperturbative minus perturbative) correction to the Gram matrix
  of a finite family of closed-universe preparations. -/
def wormholeCorrection (w : World) {k : ℕ} (f : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  prepGram w.G f - prepGram w.pert f

/-- On every perturbatively independent family of k preparations, the wormhole correction
  has rank at least k - 1; consequently it has unbounded rank on injective families. -/
def Result (w : World) : Prop :=
  (∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.pert f).PosDef →
      k ≤ (wormholeCorrection w f).rank + 1) ∧
  (∀ n : ℕ, ∃ (k : ℕ) (f : Fin k → ℕ), Function.Injective f ∧
      n ≤ (wormholeCorrection w f).rank)

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

theorem posDef_rank {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (h : M.PosDef) : M.rank = k := by
  have hu : IsUnit M := by
    first
    | exact h.isUnit
    | exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  rw [Matrix.rank_of_isUnit M hu]
  simp

theorem rank_sub_le' {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    (A - B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hsub : LinearMap.range (A - B).mulVecLin ≤
      (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule ℂ (Fin k → ℂ)) := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    have e : (A - B).mulVecLin x = A.mulVecLin x - B.mulVecLin x := by
      first
      | simp [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
      | (ext i; simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib])
    rw [e]
    exact Submodule.sub_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact h1.trans h2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨_, hrank, _⟩ := hw
  have key : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.pert f).PosDef →
      k ≤ (wormholeCorrection w f).rank + 1 := by
    intro k f hP
    have hk : (prepGram w.pert f).rank = k := posDef_rank hP
    have e : prepGram w.pert f = prepGram w.G f - wormholeCorrection w f := by
      unfold wormholeCorrection
      first
      | rw [sub_sub_cancel]
      | abel
    have h1 := rank_sub_le' (prepGram w.G f) (wormholeCorrection w f)
    rw [← e, hk] at h1
    have h2 := hrank k f
    omega
  refine ⟨key, fun n => ?_⟩
  obtain ⟨f, hf, hP⟩ := w.pert_indep (n + 1)
  refine ⟨n + 1, f, hf, ?_⟩
  have := key (n + 1) f hP
  omega

/-- two surviving nonperturbative states: preparations 0 and 1 survive, the rest are null -/
def v2 : ℕ → Fin 2 → ℂ := fun a m => if a = (m : ℕ) then 1 else 0

def w0 : World := ⟨deltaK, deltaK_indep, featKernel v2, fun _ f => featKernel_psd v2 f⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨h, -⟩
  have e1 : prepGram w0.pert (![0, 1, 2] : Fin 3 → ℕ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w0, prepGram, deltaK, Matrix.one_apply]
  have hP : (prepGram w0.pert (![0, 1, 2] : Fin 3 → ℕ)).PosDef := by
    rw [e1]
    first
    | exact Matrix.PosDef.one
    | exact Matrix.posDef_one
  have h3 := h 3 ![0, 1, 2] hP
  have e2 : wormholeCorrection w0 (![0, 1, 2] : Fin 3 → ℕ) =
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => if (i : ℕ) = 2 then (1 : ℂ) else 0) *
        (Matrix.of fun (_ : Fin 1) (j : Fin 3) => if (j : ℕ) = 2 then (-1 : ℂ) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wormholeCorrection, w0, prepGram, featKernel, v2, deltaK, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one]
  have hr : (wormholeCorrection w0 (![0, 1, 2] : Fin 3 → ℕ)).rank ≤ 1 := by
    rw [e2]
    first
    | exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    | exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  omega
