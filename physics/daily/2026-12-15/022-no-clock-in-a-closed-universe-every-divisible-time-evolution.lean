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
/-- An evolution law for prepared states, with times in an abelian group `T`.
  `U t a` is the preparation obtained from `a` after time `t`. -/
structure Evolution (w : World) (T : Type) [AddCommGroup T] where
  U : T → ℕ → ℕ
  /-- equal-time overlaps are preserved -/
  overlap : ∀ (t : T) (a b : ℕ), w.G (U t a) (U t b) = w.G a b
  /-- evolving by `t` and then by `s` gives the same state as evolving by `s + t`,
      up to null states -/
  comp : ∀ (s t : T) (a c : ℕ), w.G (U (s + t) a) c = w.G (U s (U t a)) c

/-- For every evolution law whose durations can be halved, all two-time overlaps
  equal the overlaps at time zero. -/
def Result (w : World) : Prop :=
  ∀ (T : Type) [AddCommGroup T], (∀ t : T, ∃ s : T, s + s = t) →
    ∀ (E : Evolution w T) (s t : T) (a b : ℕ),
      w.G (E.U s a) (E.U t b) = w.G a b

-- @@ Proof
/-- Exchange identity for matrices of rank at most one. -/
theorem exchange_of_rank {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.rank ≤ 1) (i j k l : Fin n) : A i j * A k l = A i l * A k j := by
  have hcol : ∀ c r : Fin n,
      A.mulVecLin (fun x => if x = c then (1 : K) else 0) r = A r c := by
    intro c r
    first
    | simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    | simp [Matrix.mulVec, dotProduct, Finset.sum_ite_eq']
  have h' : Module.finrank K (LinearMap.range A.mulVecLin) ≤ 1 := by
    first
    | exact h
    | simpa [Matrix.rank] using h
  have hv' : ∃ v : LinearMap.range A.mulVecLin,
      ∀ u : LinearMap.range A.mulVecLin, ∃ c : K, c • v = u := by
    first
    | exact finrank_le_one_iff.mp h'
    | exact Module.finrank_le_one_iff.mp h'
    | exact rank_le_one_iff.mp (by rw [← Module.finrank_eq_rank]; exact_mod_cast h')
  obtain ⟨v, hv⟩ := hv'
  obtain ⟨c1, h1⟩ := hv ⟨A.mulVecLin (fun x => if x = j then (1 : K) else 0),
    LinearMap.mem_range_self _ _⟩
  obtain ⟨c2, h2⟩ := hv ⟨A.mulVecLin (fun x => if x = l then (1 : K) else 0),
    LinearMap.mem_range_self _ _⟩
  have e1 : ∀ r, c1 * (v : Fin n → K) r = A r j := by
    intro r
    exact (congrFun (congrArg Subtype.val h1) r).trans (hcol j r)
  have e2 : ∀ r, c2 * (v : Fin n → K) r = A r l := by
    intro r
    exact (congrFun (congrArg Subtype.val h2) r).trans (hcol l r)
  rw [← e1 i, ← e2 k, ← e2 i, ← e1 k]
  ring

theorem cross {w : World} (h : Hypothesis w) (a b c d : ℕ) :
    w.G a b * w.G c d = w.G a d * w.G c b := by
  have e := exchange_of_rank (prepGram w.G ![a, b, c, d]) (h.2.1 4 _) 0 1 2 3
  first
  | exact e
  | simpa [prepGram] using e

theorem crossRe {w : World} (h : Hypothesis w) (a b c d : ℕ) :
    (w.G a b).re * (w.G c d).re = (w.G a d).re * (w.G c b).re := by
  have e := exchange_of_rank (prepReGram w.G ![a, b, c, d]) (h.2.2 4 _) 0 1 2 3
  first
  | exact e
  | simpa [prepReGram] using e

theorem herm (w : World) (a b : ℕ) : star (w.G a b) = w.G b a := by
  have hH : (prepGram w.G ![a, b]).IsHermitian := by
    first
    | exact (w.G_psd 2 ![a, b]).isHermitian
    | exact (w.G_psd 2 ![a, b]).1
  have e := hH.apply 1 0
  first
  | exact e
  | simpa [prepGram] using e

theorem herm_re (w : World) (a b : ℕ) : (w.G b a).re = (w.G a b).re := by
  rw [← herm w a b]
  first
  | rfl
  | simp

theorem herm_im (w : World) (a b : ℕ) : (w.G b a).im = -(w.G a b).im := by
  rw [← herm w a b]
  first
  | rfl
  | simp

/-- All overlaps are real. -/
theorem overlap_im {w : World} (h : Hypothesis w) (a b : ℕ) : (w.G a b).im = 0 := by
  have h1 : (w.G a b).re * (w.G b a).re - (w.G a b).im * (w.G b a).im
      = (w.G a a).re * (w.G b b).re - (w.G a a).im * (w.G b b).im := by
    have e := congrArg Complex.re (cross h a b b a)
    simpa only [Complex.mul_re] using e
  have h2 := crossRe h a b b a
  have h3 : (w.G a a).im = 0 := by
    have e := herm_im w a a
    linarith
  rw [h3, herm_im w a b] at h1
  have h4 : (w.G a b).im * (w.G a b).im = 0 := by linarith
  exact mul_self_eq_zero.mp h4

/-- Overlaps are symmetric. -/
theorem overlap_symm {w : World} (h : Hypothesis w) (a b : ℕ) : w.G a b = w.G b a := by
  apply Complex.ext
  · exact herm_re w b a
  · rw [overlap_im h a b, overlap_im h b a]

/-- A state of zero norm has zero overlap with everything. -/
theorem null_of_norm {w : World} (h : Hypothesis w) {x : ℕ} (hx : w.G x x = 0) (c : ℕ) :
    w.G x c = 0 := by
  have e := cross h x c c x
  rw [overlap_symm h c x, hx, zero_mul] at e
  exact mul_self_eq_zero.mp e

/-- Every overlap-preserving map of preparations squares to the identity on states. -/
theorem symmetry_sq {w : World} (h : Hypothesis w) (φ : ℕ → ℕ)
    (hφ : ∀ a b, w.G (φ a) (φ b) = w.G a b) (a c : ℕ) :
    w.G (φ (φ a)) c = w.G a c := by
  by_cases hy : w.G (φ a) (φ a) = 0
  · have hx : w.G (φ (φ a)) (φ (φ a)) = 0 := (hφ (φ a) (φ a)).trans hy
    have ha : w.G a a = 0 := (hφ a a).symm.trans hy
    exact (null_of_norm h hx c).trans (null_of_norm h ha c).symm
  · have e0 : w.G (φ (φ a)) (φ a) = w.G a (φ a) :=
      (hφ (φ a) a).trans (overlap_symm h (φ a) a)
    have e1 := cross h (φ (φ a)) c (φ a) (φ a)
    have e2 := cross h a c (φ a) (φ a)
    have e3 : w.G (φ (φ a)) c * w.G (φ a) (φ a) = w.G a c * w.G (φ a) (φ a) := by
      rw [e1, e2, e0]
    exact mul_right_cancel₀ hy e3

/-- Evolution over a time that can be halved acts trivially on states. -/
theorem frozen {w : World} (h : Hypothesis w) {T : Type} [AddCommGroup T]
    (hT : ∀ t : T, ∃ s : T, s + s = t) (E : Evolution w T) (t : T) (a c : ℕ) :
    w.G (E.U t a) c = w.G a c := by
  obtain ⟨s, hs⟩ := hT t
  rw [← hs, E.comp s s a c]
  exact symmetry_sq h (E.U s) (E.overlap s) a c

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h T _ hT E s t a b
  calc w.G (E.U s a) (E.U t b) = w.G a (E.U t b) := frozen h hT E s a _
    _ = w.G (E.U t b) a := overlap_symm h _ _
    _ = w.G b a := frozen h hT E t b a
    _ = w.G a b := overlap_symm h _ _

/-! A one-dimensional complex world, not real, with a working clock. -/

/-- The rational clock reading attached to a preparation. -/
def labelTime (a : ℕ) : ℚ := (Denumerable.eqv ℚ).symm a

/-- Advance the clock reading by `t`. -/
def clockShift (t : ℚ) (a : ℕ) : ℕ := Denumerable.eqv ℚ (labelTime a + t)

theorem labelTime_shift (t : ℚ) (a : ℕ) :
    labelTime (clockShift t a) = labelTime a + t := by
  simp [labelTime, clockShift]

theorem clockShift_add (s t : ℚ) (a : ℕ) :
    clockShift (s + t) a = clockShift s (clockShift t a) := by
  have e : labelTime a + (s + t) = labelTime (clockShift t a) + s := by
    rw [labelTime_shift]
    ring
  exact congrArg (Denumerable.eqv ℚ) e

def clockPhase (a : ℕ) : ℝ := Real.pi * ((labelTime a : ℚ) : ℝ)

theorem clockPhase_shift (t : ℚ) (a : ℕ) :
    clockPhase (clockShift t a) = clockPhase a + Real.pi * (t : ℝ) := by
  unfold clockPhase
  rw [labelTime_shift]
  push_cast
  ring

def clockVec : ℕ → Fin 1 → ℂ :=
  fun a _ => Complex.exp ((clockPhase a : ℂ) * Complex.I)

theorem clock_G (a b : ℕ) : featKernel clockVec a b =
    Complex.exp (((clockPhase a - clockPhase b : ℝ) : ℂ) * Complex.I) := by
  have hs : star (Complex.exp ((clockPhase b : ℂ) * Complex.I))
      = Complex.exp (-((clockPhase b : ℂ) * Complex.I)) := by
    have e : (starRingEnd ℂ) (Complex.exp ((clockPhase b : ℂ) * Complex.I))
        = Complex.exp (-((clockPhase b : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    exact e
  have h0 : featKernel clockVec a b = Complex.exp ((clockPhase a : ℂ) * Complex.I)
      * star (Complex.exp ((clockPhase b : ℂ) * Complex.I)) := by
    first
    | exact Fin.sum_univ_one _
    | simp [featKernel, clockVec]
  rw [h0, hs, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def clockWorld : World :=
  ⟨deltaK, deltaK_indep, featKernel clockVec, fun _ f => featKernel_psd clockVec f⟩

theorem clock_overlap (t : ℚ) (a b : ℕ) :
    featKernel clockVec (clockShift t a) (clockShift t b) = featKernel clockVec a b := by
  have e : clockPhase (clockShift t a) - clockPhase (clockShift t b)
      = clockPhase a - clockPhase b := by
    rw [clockPhase_shift, clockPhase_shift]
    ring
  rw [clock_G (clockShift t a) (clockShift t b), clock_G a b, e]

theorem clock_comp (s t : ℚ) (a c : ℕ) :
    featKernel clockVec (clockShift (s + t) a) c
      = featKernel clockVec (clockShift s (clockShift t a)) c := by
  rw [clockShift_add]

def clockEvolution : Evolution clockWorld ℚ where
  U := clockShift
  overlap := fun t a b => clock_overlap t a b
  comp := fun s t a c => clock_comp s t a c

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨clockWorld, fun h => ?_⟩
  have h1 : featKernel clockVec (clockShift 1 0) (clockShift 0 0)
      = featKernel clockVec 0 0 :=
    h ℚ (fun t => ⟨t / 2, by ring⟩) clockEvolution 1 0 0 0
  have e1 : clockPhase (clockShift 1 0) - clockPhase (clockShift 0 0) = Real.pi := by
    rw [clockPhase_shift, clockPhase_shift]
    push_cast
    ring
  have e2 : clockPhase 0 - clockPhase 0 = 0 := sub_self _
  rw [clock_G (clockShift 1 0) (clockShift 0 0), clock_G 0 0, e1, e2,
    Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
  norm_num at h1
