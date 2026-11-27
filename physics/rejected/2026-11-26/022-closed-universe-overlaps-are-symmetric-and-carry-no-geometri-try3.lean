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

/-- The nonperturbative closed-universe inner product is symmetric under exchanging
  bra and ket, and every three-state Bargmann invariant equals the product of the
  norms (no geometric phase). -/
def Result (w : World) : Prop :=
  (∀ a b : ℕ, w.G a b = w.G b a) ∧
  (∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c)

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma det_zero_of_rank_le_one {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hn : 1 < n) (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hd)
  have hr : M.rank = n := by
    first
    | simpa using Matrix.rank_of_isUnit M hu
    | simpa using Matrix.rank_unit hu.unit
  omega

lemma herm (w : World) (a b : ℕ) :
    (w.G b a).re = (w.G a b).re ∧ (w.G b a).im = -(w.G a b).im := by
  have hH : (prepGram w.G ![a, b]).IsHermitian := by
    first
    | exact (w.G_psd 2 ![a, b]).isHermitian
    | exact (w.G_psd 2 ![a, b]).1
  have e : star (prepGram w.G ![a, b] 1 0) = prepGram w.G ![a, b] 0 1 := by
    first
    | exact hH.apply 0 1
    | exact (by
        have h2 : (prepGram w.G ![a, b])ᴴ = prepGram w.G ![a, b] := hH
        have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h2
        simpa [Matrix.conjTranspose_apply] using h3)
  have e' : star (w.G b a) = w.G a b := by
    simpa [prepGram] using e
  have h1 := congrArg Complex.re e'
  have h2 := congrArg Complex.im e'
  try simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h1 h2
  try simp at h1 h2
  constructor <;> linarith

lemma diag_im (w : World) (a : ℕ) : (w.G a a).im = 0 := by
  have := (herm w a a).2
  linarith

lemma pair_eq (w : World)
    (hrk : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.G f).rank ≤ 1) (a b : ℕ) :
    w.G a a * w.G b b = w.G a b * w.G b a := by
  have hd := det_zero_of_rank_le_one (prepGram w.G ![a, b]) (by norm_num) (hrk 2 ![a, b])
  rw [Matrix.det_fin_two] at hd
  have : w.G a a * w.G b b - w.G a b * w.G b a = 0 := by simpa [prepGram] using hd
  exact sub_eq_zero.mp this

lemma pair_re (w : World)
    (hre : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b : ℕ) :
    (w.G a a).re * (w.G b b).re = (w.G a b).re * (w.G b a).re := by
  have hd := det_zero_of_rank_le_one (prepReGram w.G ![a, b]) (by norm_num) (hre 2 ![a, b])
  rw [Matrix.det_fin_two] at hd
  have : (w.G a a).re * (w.G b b).re - (w.G a b).re * (w.G b a).re = 0 := by
    simpa [prepReGram] using hd
  exact sub_eq_zero.mp this

lemma triple_re (w : World)
    (hre : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b c : ℕ) :
    (w.G a a).re * (w.G b b).re * (w.G c c).re
      - (w.G a a).re * (w.G b c).re * (w.G c b).re
      - (w.G a b).re * (w.G b a).re * (w.G c c).re
      + (w.G a b).re * (w.G b c).re * (w.G c a).re
      + (w.G a c).re * (w.G b a).re * (w.G c b).re
      - (w.G a c).re * (w.G b b).re * (w.G c a).re = 0 := by
  have hd := det_zero_of_rank_le_one (prepReGram w.G ![a, b, c]) (by norm_num)
    (hre 3 ![a, b, c])
  rw [Matrix.det_fin_three] at hd
  simpa [prepReGram] using hd

lemma im_zero (w : World)
    (hrk : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.G f).rank ≤ 1)
    (hre : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b : ℕ) :
    (w.G a b).im = 0 := by
  have hc := congrArg Complex.re (pair_eq w hrk a b)
  rw [Complex.mul_re, Complex.mul_re] at hc
  have pr := pair_re w hre a b
  have hAi : (w.G a a).im = 0 := diag_im w a
  have hyi : (w.G b a).im = -(w.G a b).im := (herm w a b).2
  have hsq : (w.G a b).im * (w.G a b).im = 0 := by
    linear_combination (w.G a b).im * hyi - hc + pr - (w.G b b).im * hAi
  exact mul_self_eq_zero.mp hsq

lemma cycle_re (w : World)
    (hre : ∀ (k : ℕ) (f : Fin k → ℕ), (prepReGram w.G f).rank ≤ 1) (a b c : ℕ) :
    (w.G a b).re * (w.G b c).re * (w.G c a).re
      = (w.G a a).re * (w.G b b).re * (w.G c c).re := by
  have D := triple_re w hre a b c
  have P1 := pair_re w hre a b
  have P2 := pair_re w hre b c
  have P3 := pair_re w hre c a
  have s1 : (w.G b a).re = (w.G a b).re := (herm w a b).1
  have s2 : (w.G c b).re = (w.G b c).re := (herm w b c).1
  have s3 : (w.G a c).re = (w.G c a).re := (herm w c a).1
  rw [s1, s2, s3] at D
  rw [s1] at P1
  rw [s2] at P2
  rw [s3] at P3
  linear_combination (1/2 : ℝ) * D - (1/2 : ℝ) * (w.G a a).re * P2
    - (1/2 : ℝ) * (w.G c c).re * P1 - (1/2 : ℝ) * (w.G b b).re * P3

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hrk, hre⟩
  have him : ∀ a b, (w.G a b).im = 0 := fun a b => im_zero w hrk hre a b
  have hof : ∀ a b, w.G a b = ((w.G a b).re : ℂ) := fun a b =>
    Complex.ext (by simp) (by simp [him a b])
  refine ⟨fun a b => ?_, fun a b c => ?_⟩
  · rw [hof a b, hof b a, (herm w a b).1]
  · rw [hof a b, hof b c, hof c a, hof a a, hof b b, hof c c]
    exact_mod_cast cycle_re w hre a b c

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec, fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  rintro ⟨hs, -⟩
  have h := congrArg Complex.im (hs 0 1)
  norm_num [featKernel, phaseVec] at h
