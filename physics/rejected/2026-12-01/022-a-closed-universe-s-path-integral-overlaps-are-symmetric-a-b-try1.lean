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
/-- The nonperturbative overlap of any two closed-universe preparations is
  symmetric under exchanging bra and ket (equivalently, it is real). -/
def Result (w : World) : Prop := ∀ a b : ℕ, w.G a b = w.G b a

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma det_zero_of_rank_le_one {R : Type*} [Field R] (M : Matrix (Fin 2) (Fin 2) R)
    (h : M.rank ≤ 1) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hd)
  have h2 : M.rank = Fintype.card (Fin 2) := Matrix.rank_of_isUnit M hu
  rw [h2] at h
  simp at h

lemma gram_two_eq (K : ℕ → ℕ → ℂ) (a b : ℕ) :
    prepGram K (![a, b] : Fin 2 → ℕ) = !![K a a, K a b; K b a, K b b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma regram_two_eq (K : ℕ → ℕ → ℂ) (a b : ℕ) :
    prepReGram K (![a, b] : Fin 2 → ℕ) =
      !![(K a a).re, (K a b).re; (K b a).re, (K b b).re] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hC, hR⟩ a b
  have dC := det_zero_of_rank_le_one _ (hC 2 ![a, b])
  have dR := det_zero_of_rank_le_one _ (hR 2 ![a, b])
  rw [gram_two_eq, Matrix.det_fin_two_of] at dC
  rw [regram_two_eq, Matrix.det_fin_two_of] at dR
  have hH : (prepGram w.G (![a, b] : Fin 2 → ℕ)).IsHermitian :=
    (w.G_psd 2 ![a, b]).isHermitian
  rw [gram_two_eq] at hH
  have h01 : star (w.G b a) = w.G a b := by
    simpa using hH.apply 0 1
  have h00 : star (w.G a a) = w.G a a := by
    simpa using hH.apply 0 0
  have r1 : (w.G b a).re = (w.G a b).re := by
    have e := congrArg Complex.re h01
    simp at e
    linarith
  have hba_im : (w.G b a).im = -(w.G a b).im := by
    have e := congrArg Complex.im h01
    simp at e
    linarith
  have ia : (w.G a a).im = 0 := by
    have e := congrArg Complex.im h00
    simp at e
    linarith
  have cR := congrArg Complex.re dC
  simp only [Complex.sub_re, Complex.mul_re, Complex.zero_re] at cR
  have p1 : (w.G a a).im * (w.G b b).im = 0 := by rw [ia, zero_mul]
  have p2 : (w.G a b).im * (w.G b a).im = -((w.G a b).im * (w.G a b).im) := by
    rw [hba_im]; ring
  have p3 : (w.G a b).re * (w.G b a).re = (w.G a b).re * (w.G a b).re := by
    rw [r1]
  have hy : (w.G a b).im * (w.G a b).im = 0 := by linarith
  have hy0 : (w.G a b).im = 0 := mul_self_eq_zero.mp hy
  apply Complex.ext
  · linarith
  · linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel phaseVec,
    fun k f => featKernel_psd phaseVec f⟩, ?_⟩
  intro h
  have e := congrArg Complex.im (h 0 1)
  simp [featKernel, phaseVec] at e
  norm_num at e
