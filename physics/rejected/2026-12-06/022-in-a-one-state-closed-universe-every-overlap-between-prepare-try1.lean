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
/-- Every nonperturbative overlap of two prepared closed-universe states is real and
  saturates the Cauchy–Schwarz bound: `G a b ∈ ℝ` and `G a b ^ 2 = G a a * G b b`. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0 ∧ w.G a b * w.G a b = w.G a a * w.G b b

-- @@ Proof
lemma det_zero_of_rank_le_one {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := by
    first
    | exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
    | exact Matrix.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  have hr : M.rank = 2 := by
    first
    | simpa using Matrix.rank_of_isUnit M hu
    | simpa using Matrix.rank_of_isUnit hu
  omega

lemma G_herm (w : World) {k : ℕ} (f : Fin k → ℕ) (i j : Fin k) :
    (w.G (f j) (f i)).re = (w.G (f i) (f j)).re ∧
      (w.G (f j) (f i)).im = -(w.G (f i) (f j)).im := by
  have e : star (w.G (f j) (f i)) = w.G (f i) (f j) := by
    first
    | exact (w.G_psd k f).isHermitian.apply i j
    | exact (w.G_psd k f).1.apply i j
    | exact congrFun (congrFun (w.G_psd k f).isHermitian i) j
  constructor
  · rw [← e]
    first
    | simp [Complex.star_def]
    | simp
    | rfl
  · rw [← e]
    first
    | simp [Complex.star_def]
    | simp

lemma core (w : World) (f : Fin 2 → ℕ)
    (hC : (prepGram w.G f).rank ≤ 1) (hR : (prepReGram w.G f).rank ≤ 1) :
    (w.G (f 0) (f 1)).im = 0 ∧
      w.G (f 0) (f 1) * w.G (f 0) (f 1) = w.G (f 0) (f 0) * w.G (f 1) (f 1) := by
  have d1 := det_zero_of_rank_le_one hC
  have d2 := det_zero_of_rank_le_one hR
  rw [Matrix.det_fin_two] at d1 d2
  have d1' : w.G (f 0) (f 0) * w.G (f 1) (f 1) - w.G (f 0) (f 1) * w.G (f 1) (f 0) = 0 := by
    exact d1
  have d2' : (w.G (f 0) (f 0)).re * (w.G (f 1) (f 1)).re
      - (w.G (f 0) (f 1)).re * (w.G (f 1) (f 0)).re = 0 := by
    exact d2
  obtain ⟨h01r, h01i⟩ := G_herm w f 0 1
  obtain ⟨-, h00i⟩ := G_herm w f 0 0
  obtain ⟨-, h11i⟩ := G_herm w f 1 1
  have a0 : (w.G (f 0) (f 0)).im = 0 := by linarith
  have b0 : (w.G (f 1) (f 1)).im = 0 := by linarith
  have re1 := congrArg Complex.re d1'
  simp only [Complex.sub_re, Complex.mul_re, Complex.zero_re] at re1
  have hq2 : (w.G (f 0) (f 1)).im * (w.G (f 0) (f 1)).im = 0 := by
    linear_combination (-1 : ℝ) * re1 + d2' + (w.G (f 0) (f 1)).im * h01i
      - (w.G (f 1) (f 1)).im * a0
  have hq : (w.G (f 0) (f 1)).im = 0 := mul_self_eq_zero.mp hq2
  refine ⟨hq, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    linear_combination (-1 : ℝ) * d2' - (w.G (f 0) (f 1)).re * h01r
      - (w.G (f 0) (f 1)).im * hq + (w.G (f 1) (f 1)).im * a0
  · simp only [Complex.mul_im]
    linear_combination 2 * (w.G (f 0) (f 1)).re * hq - (w.G (f 0) (f 0)).re * b0
      - (w.G (f 1) (f 1)).re * a0

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hC, hR⟩ a b
  have h := core w ![a, b] (hC 2 ![a, b]) (hR 2 ![a, b])
  first
  | exact h
  | simpa using h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  have h1 := (h 0 1).1
  simp [featKernel, phaseVec] at h1
