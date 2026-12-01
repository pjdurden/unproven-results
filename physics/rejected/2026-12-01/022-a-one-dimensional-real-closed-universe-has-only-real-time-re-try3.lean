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
/-- Every nonperturbative closed-universe overlap is symmetric under exchanging the two
  preparations (time-reversal symmetric, hence real), and its square equals the
  product of the two norms. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a ∧ w.G a b * w.G a b = w.G a a * w.G b b

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma herm_entry (w : World) (a b : ℕ) : star (w.G b a) = w.G a b := by
  have h := (w.G_psd 2 ![a, b]).isHermitian
  first
  | (have h1 := h.apply 0 1
     simpa [prepGram] using h1)
  | (have h1 := congr_fun (congr_fun h 0) 1
     simpa [prepGram, Matrix.conjTranspose_apply] using h1)

lemma det_nonneg_entry (w : World) (a b : ℕ) :
    0 ≤ w.G a a * w.G b b - w.G a b * w.G b a := by
  have h := (w.G_psd 2 ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simpa [prepGram] using h

lemma re_det_zero (w : World)
    (hre : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b : ℕ) :
    (w.G a a).re * (w.G b b).re - (w.G a b).re * (w.G b a).re = 0 := by
  by_contra hne
  have hdet : (prepReGram w.G ![a, b]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [prepReGram] using hne
  have hu : IsUnit (prepReGram w.G ![a, b]) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hr : (prepReGram w.G ![a, b]).rank = 2 := by
    first
    | simpa using Matrix.rank_of_isUnit _ hu
    | simpa using Matrix.rank_of_isUnit hu
  have h2 := hre 2 ![a, b]
  rw [hr] at h2
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, -, hre⟩ a b
  have hab : (starRingEnd ℂ) (w.G b a) = w.G a b := herm_entry w a b
  have haa : (starRingEnd ℂ) (w.G a a) = w.G a a := herm_entry w a a
  have hbb : (starRingEnd ℂ) (w.G b b) = w.G b b := herm_entry w b b
  have e1 : (w.G b a).re = (w.G a b).re := by
    have h := congrArg Complex.re hab
    simpa using h
  have e2 : (w.G b a).im = -(w.G a b).im := by
    have h := congrArg Complex.im hab
    simp at h
    linarith
  have ea : (w.G a a).im = 0 := by
    have h := congrArg Complex.im haa
    simp at h
    linarith
  have eb : (w.G b b).im = 0 := by
    have h := congrArg Complex.im hbb
    simp at h
    linarith
  have hdet := det_nonneg_entry w a b
  have hd : 0 ≤ (w.G a a * w.G b b - w.G a b * w.G b a).re := by
    first
    | exact (Complex.le_def.mp hdet).1
    | exact (Complex.nonneg_iff.mp hdet).1
  rw [Complex.sub_re, Complex.mul_re, Complex.mul_re] at hd
  rw [e1, e2, ea] at hd
  have hr := re_det_zero w hre a b
  rw [e1] at hr
  have hsq : (w.G a b).im * (w.G a b).im ≤ 0 := by nlinarith
  have him : (w.G a b).im = 0 :=
    mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _))
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · exact e1.symm
    · linarith
  · apply Complex.ext
    · rw [Complex.mul_re, Complex.mul_re, him, ea]
      linear_combination -hr
    · rw [Complex.mul_im, Complex.mul_im, him, ea, eb]
      ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  have h1 := (h 0 1).1
  have h2 := congrArg Complex.im h1
  first
  | (norm_num [featKernel, phaseVec] at h2; done)
  | (norm_num [featKernel, phaseVec, Complex.star_def] at h2; done)
  | (simp [featKernel, phaseVec, Complex.star_def] at h2; norm_num at h2)
