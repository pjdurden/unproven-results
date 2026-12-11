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
/-- The three-state Bargmann invariant of any closed-universe preparations equals the
  product of their norms: zero geometric phase, maximal coherence. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c

-- @@ Proof
open scoped ComplexOrder
open scoped Matrix

lemma det_eq_zero_of_rank {k : ℕ} (hk : 1 < k) (M : Matrix (Fin k) (Fin k) ℂ)
    (hr : M.rank ≤ 1) : M.det = 0 := by
  by_contra hne
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)
  have h2 : M.rank = Fintype.card (Fin k) := Matrix.rank_of_isUnit M hu
  rw [h2, Fintype.card_fin] at hr
  omega

lemma key (aa bb cc ab ba bc cb ac ca : ℂ)
    (hab : aa * bb = ab * ba) (hbc : bb * cc = bc * cb) (hac : aa * cc = ac * ca)
    (h3 : aa * bb * cc - aa * bc * cb - ab * ba * cc + ab * bc * ca + ac * ba * cb
      - ac * bb * ca = 0)
    (hs : star (ab * bc * ca) = ac * cb * ba) (hd : star (aa * bb * cc) = aa * bb * cc) :
    ab * bc * ca = aa * bb * cc := by
  have hsum : ab * bc * ca + ac * cb * ba = 2 * (aa * bb * cc) := by
    linear_combination h3 - aa * hbc - cc * hab - bb * hac
  have hprod : (ab * bc * ca) * (ac * cb * ba) = (aa * bb * cc) ^ 2 := by
    linear_combination (-(bc * cb * (ac * ca))) * hab - (aa * bb * (ac * ca)) * hbc
      - (aa * bb * (bb * cc)) * hac
  have hfac : (ab * bc * ca - aa * bb * cc) * (ac * cb * ba - aa * bb * cc) = 0 := by
    linear_combination hprod - (aa * bb * cc) * hsum
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · have hQ : ac * cb * ba = aa * bb * cc := sub_eq_zero.mp h
    calc ab * bc * ca = star (star (ab * bc * ca)) := (star_star _).symm
      _ = star (aa * bb * cc) := by rw [hs, hQ]
      _ = aa * bb * cc := hd

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h a b c
  have h2 : ∀ x y : ℕ, w.G x x * w.G y y = w.G x y * w.G y x := by
    intro x y
    have hd := det_eq_zero_of_rank (by norm_num) _ (h.2.1 2 ![x, y])
    rw [Matrix.det_fin_two] at hd
    simp [prepGram] at hd
    linear_combination hd
  have hc : ∀ x y : ℕ, star (w.G y x) = w.G x y := by
    intro x y
    have hH := (w.G_psd 2 ![x, y]).isHermitian
    have e := hH.apply 0 1
    simpa [prepGram] using e
  have h3 : w.G a a * w.G b b * w.G c c - w.G a a * w.G b c * w.G c b
      - w.G a b * w.G b a * w.G c c + w.G a b * w.G b c * w.G c a
      + w.G a c * w.G b a * w.G c b - w.G a c * w.G b b * w.G c a = 0 := by
    have hd := det_eq_zero_of_rank (by norm_num) _ (h.2.1 3 ![a, b, c])
    rw [Matrix.det_fin_three] at hd
    simp [prepGram] at hd
    linear_combination hd
  have hs : star (w.G a b * w.G b c * w.G c a) = w.G a c * w.G c b * w.G b a := by
    first
    | (rw [star_mul', star_mul', hc b a, hc c b, hc a c]; ring)
    | (simp only [star_mul', hc]; ring)
  have hd : star (w.G a a * w.G b b * w.G c c) = w.G a a * w.G b b * w.G c c := by
    first
    | rw [star_mul', star_mul', hc a a, hc b b, hc c c]
    | simp only [star_mul', hc]
  exact key _ _ _ _ _ _ _ _ _ (h2 a b) (h2 b c) (h2 a c) h3 hs hd

/-- two orthonormal directions: preparation 0 versus all others -/
def twoVec : ℕ → Fin 2 → ℂ := fun a => if a = 0 then ![1, 0] else ![0, 1]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨deltaK, deltaK_indep, featKernel twoVec, fun k f => featKernel_psd twoVec f⟩, ?_⟩
  intro hR
  have h := hR 0 1 2
  change featKernel twoVec 0 1 * featKernel twoVec 1 2 * featKernel twoVec 2 0 =
    featKernel twoVec 0 0 * featKernel twoVec 1 1 * featKernel twoVec 2 2 at h
  have e1 : featKernel twoVec 0 1 = 0 := by simp [featKernel, twoVec, Fin.sum_univ_two]
  have e0 : featKernel twoVec 0 0 = 1 := by simp [featKernel, twoVec, Fin.sum_univ_two]
  have e11 : featKernel twoVec 1 1 = 1 := by simp [featKernel, twoVec, Fin.sum_univ_two]
  have e2 : featKernel twoVec 2 2 = 1 := by simp [featKernel, twoVec, Fin.sum_univ_two]
  rw [e1, e0, e11, e2] at h
  simp at h
