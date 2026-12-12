-- @@ Hyp
/-!
Swampland de Sitter conjecture (Obied–Ooguri–Spodyneiko–Vafa 2018), qualitative form.

A `World` is the low-energy effective field theory (EFT) of a theory of quantum gravity:
`n` real scalar fields with a flat field-space metric, a scalar potential `V` (in Planck
units with reduced Planck mass `Mpl`), minimally coupled to Einstein gravity in a flat
FRW universe. The fields also record one cosmological background solution `φ(t), H(t)`.
These fields satisfy the Klein–Gordon equations and the Friedmann constraint.
They are modelling assumptions only. They say nothing about de Sitter vacua.

The hypothesis says there is no metastable de Sitter vacuum: no point of field space is a
local minimum of `V` with strictly positive vacuum energy. Any positive potential energy
must therefore roll.
-/

/-- Low-energy EFT of a quantum-gravity theory: scalar fields plus gravity, together with
one FRW background solution. -/
structure World : Type where
  /-- number of real scalar fields (moduli) -/
  n : ℕ
  /-- scalar potential on field space `ℝⁿ` (flat metric) -/
  V : (Fin n → ℝ) → ℝ
  V_smooth : ContDiff ℝ 2 V
  /-- reduced Planck mass -/
  Mpl : ℝ
  Mpl_pos : 0 < Mpl
  /-- a homogeneous cosmological field trajectory -/
  φ : ℝ → Fin n → ℝ
  /-- Hubble rate along that trajectory -/
  H : ℝ → ℝ
  φ_smooth : ContDiff ℝ 2 φ
  /-- Klein–Gordon equations in FRW: `φᵢ'' + 3 H φᵢ' + ∂ᵢV(φ) = 0` -/
  KG : ∀ t (i : Fin n),
    deriv (deriv (fun s => φ s i)) t + 3 * H t * deriv (fun s => φ s i) t
      + fderiv ℝ V (φ t) (Pi.single i 1) = 0
  /-- Friedmann constraint: `3 Mpl² H² = ½ |φ'|² + V(φ)` -/
  friedmann : ∀ t,
    3 * Mpl ^ 2 * H t ^ 2 = (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2 + V (φ t)

/-- No metastable de Sitter vacuum: no local minimum of the potential has positive
vacuum energy. -/
def Hypothesis (w : World) : Prop :=
  ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 0, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 0,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  rintro ⟨p, _, hp⟩
  simp at hp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  simp only [Hypothesis, not_not]
  exact ⟨0, isLocalMin_const, by norm_num⟩

-- @@ Stmt
/-- A barrier-enclosed basin of the potential (the value at the centre `p` is strictly
below every value on the sphere of radius `r`) always contains, strictly inside, a point
of non-positive vacuum energy. -/
def Result (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (r : ℝ), 0 < r →
    (∀ q, dist q p = r → w.V p < w.V q) →
    ∃ x, dist x p < r ∧ w.V x ≤ 0

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw p r hr hsph
  have hc : Continuous w.V := w.V_smooth.continuous
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall p r).exists_isMinOn
    ⟨p, Metric.mem_closedBall_self hr.le⟩ hc.continuousOn
  have hxlt : dist x p < r := by
    rcases (Metric.mem_closedBall.mp hx).lt_or_eq with h | h
    · exact h
    · exact absurd (hmin (Metric.mem_closedBall_self hr.le)) (not_le.mpr (hsph x h))
  have hnhds : Metric.closedBall p r ∈ nhds x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hxlt))
      Metric.ball_subset_closedBall
  have hloc : IsLocalMin w.V x := hmin.isLocalMin hnhds
  refine ⟨x, hxlt, ?_⟩
  exact not_lt.mp fun hpos => hw ⟨x, hloc, hpos⟩

/-- A single modulus with a positive-energy quadratic well. -/
def Vex : (Fin 1 → ℝ) → ℝ := fun x => 3 + (x 0) ^ 2

lemma Vex_min : IsLocalMin Vex 0 := by
  unfold IsLocalMin IsMinFilter
  exact Filter.Eventually.of_forall fun y => by
    simp only [Vex, Pi.zero_apply]
    nlinarith [sq_nonneg (y 0)]

lemma coord_smooth : ContDiff ℝ 2 (fun x : Fin 1 → ℝ => x 0) :=
  contDiff_pi.1 contDiff_id 0

lemma Vex_smooth : ContDiff ℝ 2 Vex := by
  unfold Vex
  exact contDiff_const.add (coord_smooth.pow 2)

def wEx : World where
  n := 1
  V := Vex
  V_smooth := Vex_smooth
  Mpl := 1
  Mpl_pos := one_pos
  φ := fun _ => 0
  H := fun _ => 1
  φ_smooth := contDiff_const
  KG := by
    intro t i
    simp [Vex_min.fderiv_eq_zero]
  friedmann := by
    intro t
    norm_num [Vex]

lemma Vex_sphere : ∀ q : Fin 1 → ℝ, dist q (0 : Fin 1 → ℝ) = 1 →
    Vex (0 : Fin 1 → ℝ) < Vex q := by
  intro q hq
  simp only [Vex, Pi.zero_apply]
  have hq0 : q 0 ≠ 0 := by
    intro h0
    have hq' : q = (0 : Fin 1 → ℝ) := funext fun i : Fin 1 => by
      rw [Subsingleton.elim i (0 : Fin 1)]
      simpa using h0
    rw [hq', dist_self] at hq
    norm_num at hq
  have hpos : 0 < q 0 ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hq0))
  nlinarith

lemma Vex_pos : ∀ y : Fin 1 → ℝ, ¬ Vex y ≤ 0 := by
  intro y hy
  simp only [Vex] at hy
  nlinarith [sq_nonneg (y 0)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wEx, fun h => ?_⟩
  have hs : ∀ q : Fin wEx.n → ℝ, dist q 0 = 1 → wEx.V 0 < wEx.V q := Vex_sphere
  obtain ⟨x, -, hx⟩ := h 0 1 one_pos hs
  exact Vex_pos x hx
