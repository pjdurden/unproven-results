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
/-- Closed-universe overlaps are real and symmetric (no T-odd interference), each
  squared overlap equals the product of the norms, and any preparation can be
  cancelled against a nonnull one by a real-weighted superposition. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ,
    w.G a b = w.G b a ∧
    w.G a b ^ 2 = w.G a a * w.G b b ∧
    (w.G b b ≠ 0 → ∃ t : ℝ,
      w.G a a + (t : ℂ) * (w.G a b + w.G b a) + (t : ℂ) ^ 2 * w.G b b = 0)

-- @@ Proof
lemma rank_le_one_det {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := by
    first
    | exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
    | exact (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)
  have h2 : M.rank = 2 := by
    first
    | simpa using Matrix.rank_of_isUnit M hu
    | simpa using Matrix.rank_unit hu.unit
  omega

lemma gram_det_C (w : World)
    (hrk : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.G f).rank ≤ 1) (a b : ℕ) :
    w.G a a * w.G b b = w.G a b * w.G b a := by
  have h := rank_le_one_det _ (hrk 2 ![a, b])
  rw [Matrix.det_fin_two] at h
  simpa [prepGram, sub_eq_zero] using h

lemma gram_det_R (w : World)
    (hre : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b : ℕ) :
    (w.G a a).re * (w.G b b).re = (w.G a b).re * (w.G b a).re := by
  have h := rank_le_one_det _ (hre 2 ![a, b])
  rw [Matrix.det_fin_two] at h
  simpa [prepReGram, sub_eq_zero] using h

lemma herm (w : World) (a b : ℕ) : (starRingEnd ℂ) (w.G b a) = w.G a b := by
  have hH : (prepGram w.G ![a, b]).IsHermitian := by
    first
    | exact (w.G_psd 2 ![a, b]).isHermitian
    | exact (w.G_psd 2 ![a, b]).1
  have h : star (prepGram w.G ![a, b] 1 0) = prepGram w.G ![a, b] 0 1 := by
    first
    | exact hH.apply 0 1
    | exact (congrFun (congrFun hH 0) 1 : _)
  first
  | simpa [prepGram] using h
  | exact h

lemma diag_im (w : World) (b : ℕ) : (w.G b b).im = 0 := by
  have h := congrArg Complex.im (herm w b b)
  rw [Complex.conj_im] at h
  linarith

lemma key (p q x y : ℂ) (hC : p * q = x * y) (hR : p.re * q.re = x.re * y.re)
    (hy : (starRingEnd ℂ) y = x) (hp : (starRingEnd ℂ) p = p) :
    x ^ 2 = p * q ∧ y = x ∧ x.im = 0 := by
  have hyre : y.re = x.re := by
    have h := congrArg Complex.re hy
    rw [Complex.conj_re] at h
    exact h
  have hyim : x.im = -y.im := by
    have h := congrArg Complex.im hy
    rw [Complex.conj_im] at h
    linarith
  have hpim : p.im = 0 := by
    have h := congrArg Complex.im hp
    rw [Complex.conj_im] at h
    linarith
  have hC' : p.re * q.re - p.im * q.im = x.re * y.re - x.im * y.im := by
    have h := congrArg Complex.re hC
    rw [Complex.mul_re, Complex.mul_re] at h
    exact h
  have hsq : x.im * x.im = 0 := by
    linear_combination hR - hC' + x.im * hyim - q.im * hpim
  have hxim : x.im = 0 := mul_self_eq_zero.mp hsq
  have hyx : y = x := Complex.ext hyre (by linarith)
  refine ⟨?_, hyx, hxim⟩
  rw [hC, hyx, sq]

lemma cancel (p q x : ℂ) (hq : q ≠ 0) (h : x ^ 2 = p * q) :
    p + -x / q * (x + x) + (-x / q) ^ 2 * q = 0 := by
  have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  linear_combination (x ^ 2 * q⁻¹ - p) * hqinv - q⁻¹ * h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw a b
  obtain ⟨_, hrk, hre⟩ := hw
  obtain ⟨hsq, hyx, hxim⟩ := key _ _ _ _ (gram_det_C w hrk a b) (gram_det_R w hre a b)
    (herm w a b) (herm w a a)
  have hqim : (w.G b b).im = 0 := diag_im w b
  refine ⟨hyx.symm, hsq, ?_⟩
  intro hq0
  have hxr : (((w.G a b).re : ℝ) : ℂ) = w.G a b := Complex.ext (by simp) (by simp [hxim])
  have hqr : (((w.G b b).re : ℝ) : ℂ) = w.G b b := Complex.ext (by simp) (by simp [hqim])
  refine ⟨-(w.G a b).re / (w.G b b).re, ?_⟩
  have ht : (((-(w.G a b).re / (w.G b b).re : ℝ)) : ℂ) = -w.G a b / w.G b b := by
    first
    | (push_cast; rw [hxr, hqr])
    | rw [Complex.ofReal_div, Complex.ofReal_neg, hxr, hqr]
  rw [ht, hyx]
  exact cancel _ _ _ hq0 hsq

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  have h1 := congrArg Complex.im (h 0 1).1
  have hs : star Complex.I = -Complex.I := by
    first
    | exact Complex.conj_I
    | simp
  simp [featKernel, phaseVec, hs] at h1 <;> norm_num at h1
