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
/-- Positive-energy regions have their minimum on the boundary, and confining potentials
have a global minimum with non-positive vacuum energy. -/
def Result (w : World) : Prop :=
  (∀ (c : Fin w.n → ℝ) (r : ℝ), 0 < r →
      (∀ x ∈ Metric.closedBall c r, 0 < w.V x) →
      ∃ q ∈ Metric.sphere c r, ∀ x ∈ Metric.closedBall c r, w.V q ≤ w.V x) ∧
  (Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop →
      ∃ p, w.V p ≤ 0 ∧ ∀ x, w.V p ≤ w.V x)

-- @@ Proof
theorem part1 (w : World) (h : Hypothesis w) (c : Fin w.n → ℝ) (r : ℝ) (hr : 0 < r)
    (hpos : ∀ x ∈ Metric.closedBall c r, 0 < w.V x) :
    ∃ q ∈ Metric.sphere c r, ∀ x ∈ Metric.closedBall c r, w.V q ≤ w.V x := by
  unfold Hypothesis at h
  obtain ⟨p, hp, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn
    ⟨c, Metric.mem_closedBall_self hr.le⟩ w.V_smooth.continuous.continuousOn
  have hmin' : ∀ x ∈ Metric.closedBall c r, w.V p ≤ w.V x := isMinOn_iff.mp hmin
  by_cases hs : p ∈ Metric.sphere c r
  · exact ⟨p, hs, hmin'⟩
  · exfalso
    have hlt : dist p c < r := by
      have h1 : dist p c ≤ r := Metric.mem_closedBall.mp hp
      have h2 : dist p c ≠ r := fun e => hs (Metric.mem_sphere.mpr e)
      exact lt_of_le_of_ne h1 h2
    have hnhds : Metric.closedBall c r ∈ nhds p :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hlt))
        Metric.ball_subset_closedBall
    have hloc : IsLocalMin w.V p :=
      Filter.eventually_of_mem hnhds (fun y hy => hmin' y hy)
    exact h ⟨p, hloc, hpos p hp⟩

theorem part2 (w : World) (h : Hypothesis w)
    (hcoer : Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop) :
    ∃ p, w.V p ≤ 0 ∧ ∀ x, w.V p ≤ w.V x := by
  unfold Hypothesis at h
  obtain ⟨p, hp⟩ := w.V_smooth.continuous.exists_forall_le hcoer
  refine ⟨p, ?_, hp⟩
  by_contra hneg
  have hpos : 0 < w.V p := not_le.mp hneg
  have hloc : IsLocalMin w.V p := Filter.Eventually.of_forall hp
  exact h ⟨p, hloc, hpos⟩

theorem main : ∀ w : World, Hypothesis w → Result w := fun w h =>
  ⟨fun c r hr hpos => part1 w h c r hr hpos, fun hc => part2 w h hc⟩

def deadWorld : World :=
  { n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
    Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
    φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
    friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨deadWorld, ?_⟩
  intro hR
  obtain ⟨q, hq, _⟩ := hR.1 0 1 one_pos (fun x _ => by show (0:ℝ) < 3; norm_num)
  have hq0 : q = 0 := funext (fun i => i.elim0)
  have h1 : dist q 0 = 1 := Metric.mem_sphere.mp hq
  rw [hq0, dist_self] at h1
  norm_num at h1
