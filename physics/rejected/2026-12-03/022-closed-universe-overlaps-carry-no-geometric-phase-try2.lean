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
/-- Vanishing geometric phase: around any loop of three prepared closed-universe
  states, the product of nonperturbative overlaps (the Bargmann invariant) equals
  the product of their norms. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma det_zero_of_rank_le_one {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : A.rank ≤ 1) : A.det = 0 := by
  by_contra hd
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hd)
  have hr := Matrix.rank_of_isUnit A hu
  rw [Fintype.card_fin] at hr
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hrank, -⟩ a b c
  have h2 : ∀ x y, w.G x x * w.G y y = w.G x y * w.G y x := by
    intro x y
    have hd := det_zero_of_rank_le_one (le_refl 2) _ (hrank 2 ![x, y])
    have e : (prepGram w.G ![x, y]).det = w.G x x * w.G y y - w.G x y * w.G y x := by
      rw [Matrix.det_fin_two]; simp [prepGram]
    rw [e] at hd
    linear_combination hd
  have herm : ∀ x y, star (w.G y x) = w.G x y := by
    intro x y
    have := (w.G_psd 2 ![x, y]).isHermitian.apply 0 1
    simpa [prepGram] using this
  have hd3 := det_zero_of_rank_le_one (by norm_num) _ (hrank 3 ![a, b, c])
  have e3 : (prepGram w.G ![a, b, c]).det =
      w.G a a * w.G b b * w.G c c - w.G a a * w.G b c * w.G c b
      - w.G a b * w.G b a * w.G c c + w.G a b * w.G b c * w.G c a
      + w.G a c * w.G b a * w.G c b - w.G a c * w.G b b * w.G c a := by
    rw [Matrix.det_fin_three]; simp [prepGram]
  rw [e3] at hd3
  have hsum : w.G a b * w.G b c * w.G c a + w.G b a * w.G c b * w.G a c
      = 2 * (w.G a a * w.G b b * w.G c c) := by
    linear_combination hd3 - w.G a a * h2 b c - w.G c c * h2 a b - w.G b b * h2 c a
  have hprod : (w.G a b * w.G b c * w.G c a) * (w.G b a * w.G c b * w.G a c)
      = (w.G a a * w.G b b * w.G c c) * (w.G a a * w.G b b * w.G c c) := by
    linear_combination
      (-(w.G b c * w.G c b) * (w.G c a * w.G a c)) * h2 a b
      - (w.G a a * w.G b b) * (w.G c a * w.G a c) * h2 b c
      - (w.G a a * w.G b b) * (w.G b b * w.G c c) * h2 c a
  have hTs : star (w.G a b * w.G b c * w.G c a) = w.G b a * w.G c b * w.G a c := by
    simp only [star_mul', herm]
  have hPs : star (w.G a a * w.G b b * w.G c c) = w.G a a * w.G b b * w.G c c := by
    simp only [star_mul', herm]
  have hz : (w.G a b * w.G b c * w.G c a - w.G a a * w.G b b * w.G c c)
      * (w.G b a * w.G c b * w.G a c - w.G a a * w.G b b * w.G c c) = 0 := by
    linear_combination hprod - (w.G a a * w.G b b * w.G c c) * hsum
  have hstar : star (w.G a b * w.G b c * w.G c a - w.G a a * w.G b b * w.G c c)
      = w.G b a * w.G c b * w.G a c - w.G a a * w.G b b * w.G c c := by
    rw [star_sub, hTs, hPs]
  rcases mul_eq_zero.1 hz with h | h
  · linear_combination h
  · rw [← hstar] at h
    have h' := star_eq_zero.1 h
    linear_combination h'

/-- two perturbatively independent states that stay independent nonperturbatively -/
def twoVec : ℕ → Fin 2 → ℂ := fun a => if a = 0 then ![1, 0] else ![0, 1]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel twoVec, fun k f => featKernel_psd twoVec f⟩, ?_⟩
  intro h
  have h1 := h 0 1 1
  have e01 : featKernel twoVec 0 1 = 0 := by
    simp [featKernel, twoVec, Fin.sum_univ_two]
  have e00 : featKernel twoVec 0 0 = 1 := by
    simp [featKernel, twoVec, Fin.sum_univ_two]
  have e11 : featKernel twoVec 1 1 = 1 := by
    simp [featKernel, twoVec, Fin.sum_univ_two]
  change featKernel twoVec 0 1 * featKernel twoVec 1 1 * featKernel twoVec 1 0
      = featKernel twoVec 0 0 * featKernel twoVec 1 1 * featKernel twoVec 1 1 at h1
  rw [e01, e00, e11] at h1
  simp at h1
