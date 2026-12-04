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
/-- Reversal symmetry of nonperturbative closed-universe amplitudes:
  the overlap of any two prepared states is the same in both directions. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a

-- @@ Proof
lemma star_re' (u : ℂ) : (star u).re = u.re := by
  first
  | rfl
  | simp [Complex.star_def]
  | simp

lemma star_im' (u : ℂ) : (star u).im = -u.im := by
  first
  | rfl
  | simp [Complex.star_def]
  | simp

lemma herm (w : World) (a b : ℕ) : star (w.G b a) = w.G a b := by
  have h := w.G_psd 2 ![a, b]
  have hh : (prepGram w.G ![a, b]).IsHermitian := by
    first
    | exact h.isHermitian
    | exact h.1
  first
  | exact hh.apply 0 1
  | exact congrFun (congrFun hh 0) 1
  | simpa [prepGram] using hh.apply 0 1

lemma diag_im (w : World) (a : ℕ) : (w.G a a).im = 0 := by
  have h := congrArg Complex.im (herm w a a)
  rw [star_im'] at h
  linarith

lemma det_eq_zero_of_rank_le_one {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr : M.rank = 2 := by
    first
    | (rw [Matrix.rank_of_isUnit M hu]; simp)
    | (have := Matrix.rank_unit hu.unit; simpa using this)
  omega

lemma detC (w : World) (a b : ℕ) :
    (prepGram w.G ![a, b]).det = w.G a a * w.G b b - w.G a b * w.G b a := by
  rw [Matrix.det_fin_two]
  first
  | rfl
  | simp [prepGram]
  | (simp [prepGram]; ring)

lemma detR (w : World) (a b : ℕ) :
    (prepReGram w.G ![a, b]).det =
      (w.G a a).re * (w.G b b).re - (w.G a b).re * (w.G b a).re := by
  rw [Matrix.det_fin_two]
  first
  | rfl
  | simp [prepReGram]
  | (simp [prepReGram]; ring)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hC, hR⟩ a b
  have hY : (w.G b a).im = -(w.G a b).im := by
    have h := congrArg Complex.im (herm w a b)
    rw [star_im'] at h
    linarith
  have hX : (w.G b a).re = (w.G a b).re := by
    have h := congrArg Complex.re (herm w a b)
    rw [star_re'] at h
    linarith
  have hpa := diag_im w a
  have hpb := diag_im w b
  have dC := det_eq_zero_of_rank_le_one _ (hC 2 ![a, b])
  have dR := det_eq_zero_of_rank_le_one _ (hR 2 ![a, b])
  rw [detC] at dC
  rw [detR] at dR
  have r1 := congrArg Complex.re dC
  simp only [Complex.sub_re, Complex.mul_re, Complex.zero_re] at r1
  have hy : (w.G a b).im ^ 2 = 0 := by
    linear_combination (w.G a b).im * hY - r1 + dR - (w.G b b).im * hpa
  have hy0 : (w.G a b).im = 0 := by
    first
    | exact pow_eq_zero_iff (two_ne_zero) |>.mp hy
    | exact pow_eq_zero hy
  apply Complex.ext <;> linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  have h01 : featKernel phaseVec 0 1 = featKernel phaseVec 1 0 := h 0 1
  have e1 : featKernel phaseVec 0 1 = star Complex.I := by
    simp [featKernel, phaseVec]
  have e2 : featKernel phaseVec 1 0 = Complex.I := by
    simp [featKernel, phaseVec]
  rw [e1, e2] at h01
  have hi := congrArg Complex.im h01
  rw [star_im', Complex.I_im] at hi
  norm_num at hi
