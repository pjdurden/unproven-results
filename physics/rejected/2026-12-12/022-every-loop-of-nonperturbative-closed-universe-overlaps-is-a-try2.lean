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

/-- Product of overlaps along an open chain of preparations:
  `K x0 x1 * K x1 x2 * ... * K x_{n-1} x_n`. -/
def chainProd (K : ℕ → ℕ → ℂ) : List ℕ → ℂ
  | [] => 1
  | [_] => 1
  | x :: y :: rest => K x y * chainProd K (y :: rest)

/-- Bargmann loop amplitude `K a l1 * K l1 l2 * ... * K ln a`. -/
def loopProd (K : ℕ → ℕ → ℂ) (a : ℕ) (l : List ℕ) : ℂ :=
  chainProd K (a :: (l ++ [a]))

/-- Product of the norms of the states in a list. -/
def diagProd (K : ℕ → ℕ → ℂ) (l : List ℕ) : ℂ :=
  (l.map fun y => K y y).prod

/-- No geometric phase: every closed loop of nonperturbative overlaps equals the
  product of the norms of the states visited, hence is a nonnegative real number. -/
def Result (w : World) : Prop :=
  ∀ (a : ℕ) (l : List ℕ),
    loopProd w.G a l = w.G a a * diagProd w.G l ∧ 0 ≤ loopProd w.G a l

-- @@ Proof
open scoped ComplexOrder

def selRows : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0]

def selCols : Matrix (Fin 3) (Fin 2) ℂ := !![0, 0; 1, 0; 0, 1]

theorem minor_zero (w : World) (h : Hypothesis w) (x y z : ℕ) :
    w.G x y * w.G y z = w.G x z * w.G y y := by
  have hr : (prepGram w.G (![x, y, z] : Fin 3 → ℕ)).rank ≤ 1 := h.2.1 3 ![x, y, z]
  have hN : (selRows * prepGram w.G (![x, y, z] : Fin 3 → ℕ) * selCols).rank ≤ 1 :=
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hr
  have hdet : (selRows * prepGram w.G (![x, y, z] : Fin 3 → ℕ) * selCols).det
      = w.G x y * w.G y z - w.G x z * w.G y y := by
    rw [Matrix.det_fin_two]
    simp [selRows, selCols, prepGram, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] <;> ring
  by_contra hne
  have hd : (selRows * prepGram w.G (![x, y, z] : Fin 3 → ℕ) * selCols).det ≠ 0 := by
    rw [hdet]
    exact sub_ne_zero.mpr hne
  have hU : IsUnit (selRows * prepGram w.G (![x, y, z] : Fin 3 → ℕ) * selCols) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have h2 : (selRows * prepGram w.G (![x, y, z] : Fin 3 → ℕ) * selCols).rank = 2 := by
    first
    | (rw [Matrix.rank_of_isUnit _ hU]; simp)
    | (have := Matrix.rank_unit hU.unit; simpa using this)
  rw [h2] at hN
  first
  | simp at hN
  | omega

theorem chain_eq (K : ℕ → ℕ → ℂ) (hm : ∀ x y z, K x y * K y z = K x z * K y y) :
    ∀ (l : List ℕ) (x z : ℕ), chainProd K (x :: (l ++ [z])) = diagProd K l * K x z := by
  intro l
  induction l with
  | nil =>
    intro x z
    simp [chainProd, diagProd]
  | cons y l ih =>
    intro x z
    have e1 : chainProd K (x :: ((y :: l) ++ [z])) = K x y * chainProd K (y :: (l ++ [z])) := by
      first
      | rfl
      | simp [chainProd]
    have e2 : diagProd K (y :: l) = K y y * diagProd K l := by
      simp [diagProd]
    rw [e1, ih, e2]
    linear_combination diagProd K l * hm x y z

theorem G_diag_nonneg (w : World) (a : ℕ) : 0 ≤ w.G a a := by
  have hP := w.G_psd 1 ![a]
  have e : prepGram w.G (![a] : Fin 1 → ℕ) 0 0 = w.G a a := by
    simp [prepGram]
  rw [← e]
  first
  | exact hP.diag_nonneg
  | exact Matrix.PosSemidef.diag_nonneg hP
  | (have := hP.dotProduct_mulVec_nonneg (fun _ => 1)
     simpa [dotProduct, Matrix.mulVec] using this)
  | (have := hP.2 (fun _ => 1)
     simpa [dotProduct, Matrix.mulVec] using this)

theorem diagProd_nonneg (w : World) : ∀ l : List ℕ, 0 ≤ diagProd w.G l := by
  intro l
  induction l with
  | nil => simp [diagProd]
  | cons y l ih =>
    have e2 : diagProd w.G (y :: l) = w.G y y * diagProd w.G l := by
      simp [diagProd]
    rw [e2]
    exact mul_nonneg (G_diag_nonneg w y) ih

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h a l
  have hm := minor_zero w h
  have he : loopProd w.G a l = w.G a a * diagProd w.G l := by
    unfold loopProd
    rw [chain_eq w.G hm l a a, mul_comm]
  refine ⟨he, ?_⟩
  rw [he]
  exact mul_nonneg (G_diag_nonneg w a) (diagProd_nonneg w l)

def triVec : ℕ → Fin 3 → ℂ := fun a =>
  if a = 0 then ![1, 1, 0] else if a = 1 then ![0, 1, 1] else ![1, 0, -1]

def triWorld : World :=
  ⟨deltaK, deltaK_indep, featKernel triVec, fun _ f => featKernel_psd triVec f⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨triWorld, fun h => ?_⟩
  have h01 : featKernel triVec 0 1 = 1 := by
    simp [featKernel, triVec, Fin.sum_univ_succ]
  have h12 : featKernel triVec 1 2 = -1 := by
    simp [featKernel, triVec, Fin.sum_univ_succ]
  have h20 : featKernel triVec 2 0 = 1 := by
    simp [featKernel, triVec, Fin.sum_univ_succ]
  have hl := (h 0 [1, 2]).2
  have e : loopProd triWorld.G 0 [1, 2] = -1 := by
    show featKernel triVec 0 1 * (featKernel triVec 1 2 * (featKernel triVec 2 0 * 1)) = -1
    rw [h01, h12, h20]
    norm_num
  rw [e] at hl
  have := (Complex.le_def.mp hl).1
  norm_num at this
