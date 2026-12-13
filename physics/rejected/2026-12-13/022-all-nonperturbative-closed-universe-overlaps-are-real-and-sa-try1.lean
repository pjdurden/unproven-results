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
/-- Every nonperturbative overlap of closed-universe preparations is real, and every
  pair of preparations saturates the Cauchy-Schwarz inequality. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0 ∧
    Complex.normSq (w.G a b) = (w.G a a).re * (w.G b b).re

-- @@ Proof
lemma det_zero_of_rank_le_one {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hdu : IsUnit M.det := isUnit_iff_ne_zero.mpr hd
  have hu : IsUnit M := by
    first
    | exact (Matrix.isUnit_iff_isUnit_det M).mpr hdu
    | exact Matrix.isUnit_iff_isUnit_det.mpr hdu
  have h2 : M.rank = 2 := by
    first
    | (rw [Matrix.rank_of_isUnit M hu]; simp)
    | (simpa using Matrix.rank_of_isUnit M hu)
    | (rw [Matrix.rank_of_isUnit hu]; simp)
  omega

lemma star_re' (z : ℂ) : (star z).re = z.re := by
  first
  | rfl
  | simp
  | simp [Complex.star_def]

lemma star_im' (z : ℂ) : (star z).im = -z.im := by
  first
  | rfl
  | simp
  | simp [Complex.star_def]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hyp a b
  obtain ⟨_, hC1, hR1⟩ := hyp
  have hH : (prepGram w.G ![a, b]).IsHermitian := by
    first
    | exact (w.G_psd 2 ![a, b]).1
    | exact (w.G_psd 2 ![a, b]).isHermitian
  have hab : star (w.G b a) = w.G a b := by
    first
    | simpa [prepGram] using hH.apply 0 1
    | (have := congrArg (fun M => M 0 1) hH
       simpa [prepGram, Matrix.conjTranspose_apply] using this)
  have haa : star (w.G a a) = w.G a a := by
    first
    | simpa [prepGram] using hH.apply 0 0
    | (have := congrArg (fun M => M 0 0) hH
       simpa [prepGram, Matrix.conjTranspose_apply] using this)
  have h1 : (w.G b a).re = (w.G a b).re := by
    have := congrArg Complex.re hab
    rw [star_re'] at this
    exact this
  have h2 : (w.G b a).im = -(w.G a b).im := by
    have := congrArg Complex.im hab
    rw [star_im'] at this
    linarith
  have ha0 : (w.G a a).im = 0 := by
    have := congrArg Complex.im haa
    rw [star_im'] at this
    linarith
  have hC : w.G a a * w.G b b - w.G a b * w.G b a = 0 := by
    have h := det_zero_of_rank_le_one _ (hC1 2 ![a, b])
    rw [Matrix.det_fin_two] at h
    simpa [prepGram] using h
  have hR : (w.G a a).re * (w.G b b).re - (w.G a b).re * (w.G b a).re = 0 := by
    have h := det_zero_of_rank_le_one _ (hR1 2 ![a, b])
    rw [Matrix.det_fin_two] at h
    simpa [prepReGram] using h
  have hCre := congrArg Complex.re hC
  rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.zero_re] at hCre
  rw [ha0, h1, h2] at hCre
  rw [h1] at hR
  have hsq : (w.G a b).im * (w.G a b).im = 0 := by
    linear_combination hR - hCre
  refine ⟨mul_self_eq_zero.mp hsq, ?_⟩
  rw [Complex.normSq_apply]
  linear_combination hsq - hR

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  have h01 : (featKernel phaseVec 0 1).im = 0 := (h 0 1).1
  have e : (featKernel phaseVec 0 1).im = -1 := by
    first
    | (simp [featKernel, phaseVec]; done)
    | (simp [featKernel, phaseVec, Complex.mul_im, star_re', star_im']; done)
    | (norm_num [featKernel, phaseVec, Complex.star_def]; done)
    | (simp only [featKernel, Fin.sum_univ_one, phaseVec]
       norm_num [Complex.mul_im, star_re', star_im'])
  rw [e] at h01
  norm_num at h01
