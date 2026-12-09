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

/-- Open chain of overlaps x → y₁ → y₂ → ⋯ along a list of preparations. -/
def chain (K : ℕ → ℕ → ℂ) : ℕ → List ℕ → ℂ
  | _, [] => 1
  | x, y :: l => K x y * chain K y l

/-- Last preparation visited by the chain. -/
def endpt : ℕ → List ℕ → ℕ
  | x, [] => x
  | _, y :: l => endpt y l

/-- Bargmann invariant of the closed loop x → y₁ → ⋯ → yₙ → x. -/
def bargmann (K : ℕ → ℕ → ℂ) (x : ℕ) (l : List ℕ) : ℂ :=
  chain K x l * K (endpt x l) x

/-- Every Bargmann invariant of nonperturbative closed-universe overlaps is a
  nonnegative real number: no loop of preparations carries a geometric phase. -/
def Result (w : World) : Prop :=
  ∀ (x : ℕ) (l : List ℕ), 0 ≤ bargmann w.G x l

-- @@ Proof
open scoped ComplexOrder

def diagProd (K : ℕ → ℕ → ℂ) : List ℕ → ℂ
  | [] => 1
  | y :: l => K y y * diagProd K l

theorem rank_sub_le {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p q : Fin m → Fin n) :
    (M.submatrix p q).rank ≤ M.rank := by
  have e : M.submatrix p q =
      (Matrix.of fun (i : Fin m) (k : Fin n) => if p i = k then (1 : ℂ) else 0) * M *
        (Matrix.of fun (k : Fin n) (j : Fin m) => if k = q j then (1 : ℂ) else 0) := by
    ext i j
    simp [Matrix.mul_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem minor_zero (w : World)
    (hr : ∀ (k : ℕ) (f : Fin k → ℕ), (prepGram w.G f).rank ≤ 1) (a b c d : ℕ) :
    w.G a c * w.G b d = w.G a d * w.G b c := by
  let M := prepGram w.G (![a, b, c, d] : Fin 4 → ℕ)
  let N : Matrix (Fin 2) (Fin 2) ℂ :=
    M.submatrix (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)
  have hN : N.rank ≤ 1 := (rank_sub_le M _ _).trans (hr 4 _)
  have hdet : N.det = 0 := by
    by_contra hne
    have hu : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hne)
    have h2 := Matrix.rank_of_isUnit N hu
    rw [h2] at hN
    simp at hN
  rw [Matrix.det_fin_two] at hdet
  have e00 : N 0 0 = w.G a c := by first | rfl | simp [N, M, prepGram]
  have e01 : N 0 1 = w.G a d := by first | rfl | simp [N, M, prepGram]
  have e10 : N 1 0 = w.G b c := by first | rfl | simp [N, M, prepGram]
  have e11 : N 1 1 = w.G b d := by first | rfl | simp [N, M, prepGram]
  rw [e00, e01, e10, e11] at hdet
  linear_combination hdet

theorem diag_nonneg (w : World) (a : ℕ) : 0 ≤ w.G a a := by
  have h := w.G_psd 1 ![a]
  have h0 : 0 ≤ prepGram w.G ![a] 0 0 := by
    first
    | exact h.diag_nonneg
    | exact h.diag_nonneg 0
    | exact Matrix.PosSemidef.diag_nonneg h
    | (have h2 := h.2 (Pi.single 0 1)
       simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h2)
    | (have h2 := h.2 (Finsupp.single 0 1)
       simpa [Finsupp.sum_single_index] using h2)
  simpa [prepGram] using h0

theorem diagProd_nonneg (w : World) : ∀ l : List ℕ, 0 ≤ diagProd w.G l
  | [] => by
    simp only [diagProd]
    exact zero_le_one
  | y :: l => by
    simp only [diagProd]
    exact mul_nonneg (diag_nonneg w y) (diagProd_nonneg w l)

theorem chain_eq (w : World)
    (hm : ∀ a b c d : ℕ, w.G a c * w.G b d = w.G a d * w.G b c) (z : ℕ) (l : List ℕ) :
    ∀ x : ℕ, chain w.G x l * w.G (endpt x l) z = w.G x z * diagProd w.G l := by
  induction l with
  | nil =>
    intro x
    simp [chain, endpt, diagProd]
  | cons y l ih =>
    intro x
    simp only [chain, endpt, diagProd]
    have h1 := ih y
    linear_combination (w.G x y) * h1 + (diagProd w.G l) * hm x y y z

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw x l
  have hm := minor_zero w hw.2.1
  have e := chain_eq w hm x l x
  unfold bargmann
  rw [e]
  exact mul_nonneg (diag_nonneg w x) (diagProd_nonneg w l)

/-- three qubit states (1,0), (1,1), (1,i) -/
def qVec : ℕ → Fin 2 → ℂ := fun a =>
  ![1, if a = 0 then 0 else if a = 1 then 1 else Complex.I]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel qVec, fun k f => featKernel_psd qVec f⟩, ?_⟩
  intro h
  have h1 := h 0 [1, 2]
  have e : bargmann (featKernel qVec) 0 [1, 2] = 1 - Complex.I := by
    simp [bargmann, chain, endpt, featKernel, qVec, Fin.sum_univ_two, Complex.star_def]
    <;> ring
  rw [e] at h1
  have h2 := (Complex.le_def.mp h1).2
  norm_num at h2
