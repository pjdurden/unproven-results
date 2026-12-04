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
/-- The nonperturbative (wormhole) correction to the semiclassical inner product. -/
def corr (w : World) : ℕ → ℕ → ℂ := fun a b => w.pert a b - w.G a b

/-- The wormhole correction is not of finite rank: for every `n` some family of
  distinct preparations sees a correction of rank at least `n`. -/
def Result (w : World) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (f : Fin k → ℕ), Function.Injective f ∧
    n ≤ (prepGram (corr w) f).rank

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma rank_add_le' {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  first
  | exact Matrix.rank_add_le A B
  | exact Matrix.rank_add_le
  | (have h : LinearMap.range (A + B).mulVecLin ≤
          LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
        rintro _ ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x)
          (LinearMap.mem_range_self _ x)
     exact (Submodule.finrank_mono h).trans
       (Submodule.finrank_add_le_finrank_add_finrank _ _))

lemma posDef_rank {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.PosDef) :
    A.rank = k := by
  have hu : IsUnit A := by
    first
    | exact hA.isUnit
    | exact Matrix.PosDef.isUnit hA
    | exact (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA.det_pos.ne')
    | (rw [← Matrix.mulVec_injective_iff_isUnit]
       intro x y hxy
       by_contra hne
       have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
       have hpos := hA.2 (x - y) hz
       rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos
       exact lt_irrefl _ hpos)
  rw [Matrix.rank_of_isUnit A hu]
  simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hrank, -⟩ n
  obtain ⟨f, hinj, hpd⟩ := w.pert_indep (n + 1)
  refine ⟨n + 1, f, hinj, ?_⟩
  have hsplit : prepGram w.pert f = prepGram (corr w) f + prepGram w.G f := by
    ext i j
    simp [prepGram, corr, sub_add_cancel]
  have h1 : (prepGram w.pert f).rank = n + 1 := posDef_rank (prepGram w.pert f) hpd
  have h2 := rank_add_le' (prepGram (corr w) f) (prepGram w.G f)
  rw [← hsplit, h1] at h2
  have h3 := hrank (n + 1) f
  omega

/-- incidence matrix of the labels of a family -/
def Mδ {k : ℕ} (f : Fin k → ℕ) : Matrix (Fin k) (Fin (Finset.univ.sup f + 1)) ℂ :=
  Matrix.of fun i m => if f i = (m : ℕ) then 1 else 0

lemma deltaK_gram {k : ℕ} (f : Fin k → ℕ) :
    prepGram deltaK f = Mδ f * Matrix.conjTranspose (Mδ f) := by
  ext i j
  simp only [prepGram, deltaK, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Mδ]
  have hi : f i < Finset.univ.sup f + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  rw [Finset.sum_eq_single (⟨f i, hi⟩ : Fin (Finset.univ.sup f + 1))]
  · by_cases h : f i = f j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro m _ hm
    have hne : f i ≠ (m : ℕ) := fun h => hm (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma deltaK_psd (k : ℕ) (f : Fin k → ℕ) : (prepGram deltaK f).PosSemidef := by
  rw [deltaK_gram]
  first
  | exact Matrix.posSemidef_self_mul_conjTranspose _
  | exact Matrix.PosSemidef.self_mul_conjTranspose _

/-- A world with no nonperturbative correction at all. -/
def wδ : World := ⟨deltaK, deltaK_indep, deltaK, deltaK_psd⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wδ, ?_⟩
  intro h
  obtain ⟨k, f, -, hle⟩ := h 1
  have e : prepGram (corr wδ) f = 0 := by
    ext i j
    simp [prepGram, corr, wδ]
  rw [e, Matrix.rank_zero] at hle
  omega
