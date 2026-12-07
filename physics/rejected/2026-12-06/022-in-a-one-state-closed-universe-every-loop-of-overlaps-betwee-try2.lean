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
/-- Product of nonperturbative overlaps along the chain of preparations
  `a → c₁ → ⋯ → cₙ → b`, i.e. `G a c₁ * G c₁ c₂ * ⋯ * G cₙ b`. -/
def pathAmp (G : ℕ → ℕ → ℂ) : ℕ → List ℕ → ℕ → ℂ
  | a, [], b => G a b
  | a, c :: l, b => G a c * pathAmp G c l b

/-- Around every closed loop of prepared closed-universe states, the product of
  nonperturbative overlaps (the Bargmann invariant) equals the product of the norms
  of the states visited: no geometric phase arises along any cycle. -/
def Result (w : World) : Prop :=
  ∀ (a : ℕ) (l : List ℕ),
    pathAmp w.G a l a = w.G a a * (l.map fun c => w.G c c).prod

-- @@ Proof
/-- Rank at most one forces every non-principal 2×2 minor on three preparations to vanish. -/
theorem minor_exchange (G : ℕ → ℕ → ℂ)
    (h : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram G f).rank ≤ 1) (a c b : ℕ) :
    G a c * G c b = G a b * G c c := by
  have hM : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℂ) *
        prepGram G (![a, c, b] : Fin 3 → ℕ) *
        (!![0, 0; 1, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℂ) =
      !![G a c, G a b; G c c, G c b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prepGram, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecHead,
        Matrix.vecTail] <;> rfl
  have hr : ((!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℂ) *
        prepGram G (![a, c, b] : Fin 3 → ℕ) *
        (!![0, 0; 1, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℂ)).rank ≤ 1 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (h 3 _))
  rw [hM] at hr
  by_contra hne
  have hdet : (!![G a c, G a b; G c c, G c b] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    intro h0
    exact hne (sub_eq_zero.mp h0)
  have hu : IsUnit (!![G a c, G a b; G c c, G c b] : Matrix (Fin 2) (Fin 2) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.rank_of_isUnit _ hu] at hr
  simp at hr

/-- Collapsing a chain of overlaps link by link. -/
theorem pathAmp_eq (G : ℕ → ℕ → ℂ) (hm : ∀ a c b : ℕ, G a c * G c b = G a b * G c c) :
    ∀ (l : List ℕ) (a b : ℕ), pathAmp G a l b = G a b * (l.map fun c => G c c).prod
  | [], a, b => by simp [pathAmp]
  | c :: l, a, b => by
      rw [pathAmp, pathAmp_eq G hm l c b, List.map_cons, List.prod_cons]
      rw [← mul_assoc, hm a c b, mul_assoc]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw a l
  exact pathAmp_eq w.G (minor_exchange w.G hw.2.1) l a a

/-- Two orthonormal states, all later preparations null. -/
def basisVec : ℕ → Fin 2 → ℂ := fun a m => if (m : ℕ) = a then 1 else 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel basisVec,
    fun k f => featKernel_psd basisVec f⟩, ?_⟩
  intro h
  have h1 := h 0 [1]
  simp [pathAmp, featKernel, basisVec, Fin.sum_univ_two] at h1
