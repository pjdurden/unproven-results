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
/-- Strict minimum principle for positive vacuum energy: on any closed field-space ball where
the potential is everywhere positive, each interior value is strictly undercut somewhere on
the boundary sphere. -/
def Result (w : World) : Prop :=
  ∀ (c : Fin w.n → ℝ) (r : ℝ),
    (∀ q ∈ Metric.closedBall c r, 0 < w.V q) →
    ∀ x ∈ Metric.ball c r, ∃ y ∈ Metric.sphere c r, w.V y < w.V x

-- @@ Proof
lemma noInteriorMin (w : World) (hH : Hypothesis w) (c : Fin w.n → ℝ) (r : ℝ)
    (hpos : ∀ q ∈ Metric.closedBall c r, 0 < w.V q)
    (z : Fin w.n → ℝ) (hz : z ∈ Metric.ball c r)
    (hmin : IsMinOn w.V (Metric.closedBall c r) z) : False := by
  apply hH
  refine ⟨z, ?_, hpos z (Metric.ball_subset_closedBall hz)⟩
  exact hmin.isLocalMin
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH c r hpos x hx
  obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn
    ⟨x, Metric.ball_subset_closedBall hx⟩ w.V_smooth.continuous.continuousOn
  have hms : m ∈ Metric.sphere c r := by
    have h1 : dist m c ≤ r := Metric.mem_closedBall.mp hm
    have h2 : ¬ dist m c < r := fun h =>
      noInteriorMin w hH c r hpos m (Metric.mem_ball.mpr h) hmin
    exact Metric.mem_sphere.mpr (le_antisymm h1 (not_lt.mp h2))
  refine ⟨m, hms, lt_of_le_of_ne
    (isMinOn_iff.mp hmin x (Metric.ball_subset_closedBall hx)) ?_⟩
  intro heq
  apply noInteriorMin w hH c r hpos x hx
  apply isMinOn_iff.mpr
  intro q hq
  rw [← heq]
  exact isMinOn_iff.mp hmin q hq

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 1, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const,
            KG := fun t i => by simp,
            friedmann := fun t => by norm_num }, ?_⟩
  intro h
  obtain ⟨y, _, hy⟩ := h 0 1 (fun _ _ => show (0:ℝ) < 3 by norm_num) 0
    (Metric.mem_ball_self one_pos)
  exact (lt_irrefl (3:ℝ)) hy

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  rintro ⟨p, hmin, hp⟩
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨y, hy, hlt⟩ := hR p (ε / 2)
    (fun q hq => lt_of_lt_of_le hp
      (hε (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (half_lt_self hε0))))
    p (Metric.mem_ball_self (half_pos hε0))
  have hd : dist y p < ε := by
    rw [Metric.mem_sphere.mp hy]
    exact half_lt_self hε0
  exact absurd (hε hd) (not_le.mpr hlt)
