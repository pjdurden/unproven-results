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
/-- Squared norm of the superposition |a⟩ + z|b⟩ under the inner product `G`
  (linear in the first slot, antilinear in the second). -/
def superNorm (G : ℕ → ℕ → ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  G a a + starRingEnd ℂ z * G a b + z * G b a + z * starRingEnd ℂ z * G b b

/-- Every two-state interferometer has a real fringe coefficient `g` of maximal size
  (`g² = ‖a‖²‖b‖²`), and the squared norm of `|a⟩ + z|b⟩` depends on the phase of `z`
  only through `Re z`. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, ∃ g : ℝ, (g : ℂ) ^ 2 = w.G a a * w.G b b ∧
    ∀ z : ℂ, superNorm w.G a b z =
      w.G a a + z * starRingEnd ℂ z * w.G b b + 2 * (z.re : ℂ) * g

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma det_zero_of_rank_le_one {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr : M.rank = 2 := by simpa using Matrix.rank_of_isUnit M hu
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw a b
  obtain ⟨-, h2, h3⟩ := hw
  -- (2) complex Gram determinant vanishes
  have hD' : w.G a a * w.G b b - w.G a b * w.G b a = 0 := by
    have h := det_zero_of_rank_le_one _ (h2 2 ![a, b])
    rw [Matrix.det_fin_two] at h
    simpa [prepGram] using h
  -- (3) real Gram determinant vanishes
  have hR' : (w.G a a).re * (w.G b b).re - (w.G a b).re * (w.G b a).re = 0 := by
    have h := det_zero_of_rank_le_one _ (h3 2 ![a, b])
    rw [Matrix.det_fin_two] at h
    simpa [prepReGram] using h
  -- (4) Hermiticity
  have hH := (w.G_psd 2 ![a, b]).isHermitian
  have hpim : (w.G a a).im = 0 := by
    have := congrArg Complex.im (hH.apply 0 0)
    simp [prepGram] at this
    linarith
  have hqim : (w.G b b).im = 0 := by
    have := congrArg Complex.im (hH.apply 1 1)
    simp [prepGram] at this
    linarith
  have e1re : (w.G b a).re = (w.G a b).re := by
    have := congrArg Complex.re (hH.apply 0 1)
    simp [prepGram] at this
    linarith
  have e1im : (w.G b a).im = -(w.G a b).im := by
    have := congrArg Complex.im (hH.apply 0 1)
    simp [prepGram] at this
    linarith
  have hDre : (w.G a a * w.G b b - w.G a b * w.G b a).re = 0 := by
    rw [hD']; simp
  rw [Complex.sub_re, Complex.mul_re, Complex.mul_re] at hDre
  -- (5) the overlap is real
  have hy2 : (w.G a b).im * (w.G a b).im = 0 := by
    linear_combination hR' - hDre + (w.G a b).im * e1im - (w.G b b).im * hpim
  have hy : (w.G a b).im = 0 := mul_self_eq_zero.mp hy2
  -- (6) maximal real fringe coefficient
  have hx2 : (w.G a b).re ^ 2 = (w.G a a).re * (w.G b b).re := by
    linear_combination -hR' - (w.G a b).re * e1re
  have hab : w.G a b = ((w.G a b).re : ℂ) := Complex.ext (by simp) (by simp [hy])
  have hba : w.G b a = ((w.G a b).re : ℂ) :=
    Complex.ext (by simp [e1re]) (by simp [e1im, hy])
  have hpa : w.G a a = ((w.G a a).re : ℂ) := Complex.ext (by simp) (by simp [hpim])
  have hqb : w.G b b = ((w.G b b).re : ℂ) := Complex.ext (by simp) (by simp [hqim])
  refine ⟨(w.G a b).re, ?_, ?_⟩
  · rw [hpa, hqb]
    exact_mod_cast hx2
  · intro z
    have hz : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    simp only [superNorm]
    rw [hab, hba]
    linear_combination (((w.G a b).re : ℂ)) * hz

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  obtain ⟨g, -, hg⟩ := h 0 1
  have h00 : featKernel phaseVec 0 0 = 1 := by simp [featKernel, phaseVec]
  have h01 : featKernel phaseVec 0 1 = -Complex.I := by
    simp [featKernel, phaseVec, Complex.conj_I]
  have h10 : featKernel phaseVec 1 0 = Complex.I := by simp [featKernel, phaseVec]
  have h11 : featKernel phaseVec 1 1 = 1 := by
    simp [featKernel, phaseVec, Complex.conj_I]
  have key : superNorm (featKernel phaseVec) 0 1 Complex.I =
      featKernel phaseVec 0 0 + Complex.I * starRingEnd ℂ Complex.I * featKernel phaseVec 1 1
        + 2 * ((Complex.I).re : ℂ) * g := hg Complex.I
  rw [superNorm, h00, h01, h10, h11] at key
  norm_num [Complex.conj_I] at key
