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
/-- Balance of closed-universe overlaps: around every triangle of preparations the
  product of the real parts of the nonperturbative overlaps is nonnegative, so no
  triangle carries an odd number of negative overlaps. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, 0 ≤ (w.G a b).re * (w.G b c).re * (w.G c a).re

-- @@ Proof
open scoped ComplexOrder

lemma det_eq_zero_of_rank_le_one {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr : M.rank = n := by
    first
    | simpa using Matrix.rank_of_isUnit M hu
    | simpa using Matrix.rank_of_isUnit hu
    | simpa using Matrix.rank_unit hu.unit
  omega

lemma minor2 (w : World)
    (h3 : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b : ℕ) :
    (w.G a a).re * (w.G b b).re - (w.G a b).re * (w.G b a).re = 0 := by
  have h := det_eq_zero_of_rank_le_one le_rfl (prepReGram w.G ![a, b]) (h3 2 ![a, b])
  rw [Matrix.det_fin_two] at h
  exact h

lemma re_symm (w : World) (a b : ℕ) : (w.G a b).re = (w.G b a).re := by
  have hH := (w.G_psd 2 ![a, b]).1
  have e : star (w.G b a) = w.G a b := by
    first
    | exact hH.apply 0 1
    | exact congrFun (congrFun hH 0) 1
  calc (w.G a b).re = (star (w.G b a)).re := by rw [e]
    _ = (w.G b a).re := by
      first
      | rfl
      | simp [Complex.star_def]
      | simp

lemma diag_re_nonneg (w : World) (a : ℕ) : 0 ≤ (w.G a a).re := by
  have hP := w.G_psd 1 (fun _ => a)
  have h : (0 : ℂ) ≤ w.G a a := by
    first
    | exact hP.diag_nonneg
    | exact hP.diag_nonneg (i := 0)
    | exact Matrix.PosSemidef.diag_nonneg hP (i := 0)
    | (have := hP.2 (fun _ => 1); simpa [prepGram, Matrix.mulVec, dotProduct] using this)
    | (have := hP.2 (fun _ => 1); simpa [prepGram, Matrix.mulVec, Matrix.dotProduct] using this)
    | (have := hP.dotProduct_mulVec_nonneg (fun _ => 1)
       simpa [prepGram, Matrix.mulVec, dotProduct] using this)
  have h2 := (Complex.le_def.mp h).1
  simpa using h2

lemma alg (A : Matrix (Fin 3) (Fin 3) ℝ) (hD : A.det = 0)
    (sx : A 1 0 = A 0 1) (sy : A 2 1 = A 1 2) (sz : A 0 2 = A 2 0)
    (m01 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0)
    (m12 : A 1 1 * A 2 2 - A 1 2 * A 2 1 = 0)
    (m20 : A 2 2 * A 0 0 - A 2 0 * A 0 2 = 0)
    (h0 : 0 ≤ A 0 0) (h1 : 0 ≤ A 1 1) (h2 : 0 ≤ A 2 2) :
    0 ≤ A 0 1 * A 1 2 * A 2 0 := by
  rw [Matrix.det_fin_three] at hD
  have key : A 0 1 * A 1 2 * A 2 0 = A 0 0 * A 1 1 * A 2 2 := by
    linear_combination (1/2 : ℝ) * hD - (1/2 : ℝ) * A 0 0 * m12 - (1/2 : ℝ) * A 2 2 * m01
      - (1/2 : ℝ) * A 1 1 * m20 - (1/2 : ℝ) * A 1 0 * A 2 1 * sz
      - (1/2 : ℝ) * A 2 0 * A 2 1 * sx - (1/2 : ℝ) * A 2 0 * A 0 1 * sy
  rw [key]
  exact mul_nonneg (mul_nonneg h0 h1) h2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw a b c
  obtain ⟨-, -, h3⟩ := hw
  exact alg (prepReGram w.G ![a, b, c])
    (det_eq_zero_of_rank_le_one (by norm_num) _ (h3 3 ![a, b, c]))
    (re_symm w b a) (re_symm w c b) (re_symm w a c)
    (minor2 w h3 a b) (minor2 w h3 b c) (minor2 w h3 c a)
    (diag_re_nonneg w a) (diag_re_nonneg w b) (diag_re_nonneg w c)

/-- three real states in a plane with pairwise negative overlaps -/
def trineVec : ℕ → Fin 2 → ℂ := fun a =>
  if a = 0 then ![1, 0] else if a = 1 then ![-1, 2] else ![-1, -2]

lemma conj_two : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  first
  | exact map_ofNat (starRingEnd ℂ) 2
  | simp
  | (apply Complex.ext <;> simp)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel trineVec,
    fun k f => featKernel_psd trineVec f⟩, ?_⟩
  intro h
  have h1 := h 0 1 2
  change 0 ≤ (featKernel trineVec 0 1).re * (featKernel trineVec 1 2).re *
    (featKernel trineVec 2 0).re at h1
  have e1 : featKernel trineVec 0 1 = -1 := by
    first
    | (simp [featKernel, trineVec, Fin.sum_univ_two, conj_two]; done)
    | (simp [featKernel, trineVec, Fin.sum_univ_two, conj_two]; norm_num)
    | norm_num [featKernel, trineVec, Fin.sum_univ_two, conj_two]
  have e2 : featKernel trineVec 1 2 = -3 := by
    first
    | (simp [featKernel, trineVec, Fin.sum_univ_two, conj_two]; done)
    | (simp [featKernel, trineVec, Fin.sum_univ_two, conj_two]; norm_num)
    | norm_num [featKernel, trineVec, Fin.sum_univ_two, conj_two]
    | (simp [featKernel, trineVec, Fin.sum_univ_two]; rw [conj_two]; norm_num)
  have e3 : featKernel trineVec 2 0 = -1 := by
    first
    | (simp [featKernel, trineVec, Fin.sum_univ_two, conj_two]; done)
    | (simp [featKernel, trineVec, Fin.sum_univ_two, conj_two]; norm_num)
    | norm_num [featKernel, trineVec, Fin.sum_univ_two, conj_two]
  rw [e1, e2, e3] at h1
  norm_num at h1
