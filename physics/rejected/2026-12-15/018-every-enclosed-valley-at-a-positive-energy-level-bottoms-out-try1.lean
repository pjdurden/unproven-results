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
/-- The valley of `p` at energy level `E`: all field values that can be connected to `p`
inside the region where the potential does not exceed `E`. -/
def valley {n : ℕ} (V : (Fin n → ℝ) → ℝ) (E : ℝ) (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  connectedComponentIn {x | V x ≤ E} p

/-- Every bounded valley with positive energy level contains a lowest point, which is a
local minimum of the potential on all of field space and has nonpositive vacuum energy. -/
def EnclosedValleysHaveNonposFloor (n : ℕ) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (E : ℝ) (p : Fin n → ℝ), 0 < E → V p ≤ E →
    Bornology.IsBounded (valley V E p) →
    ∃ q, q ∈ valley V E p ∧ (∀ x ∈ valley V E p, V q ≤ V x) ∧ IsLocalMin V q ∧ V q ≤ 0

def Result (w : World) : Prop := EnclosedValleysHaveNonposFloor w.n w.V

-- @@ Proof
theorem clopen_nhd {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (y : Y) (U : Set Y) (hU : IsOpen U) (h : connectedComponent y ⊆ U) :
    ∃ Z : Set Y, IsClopen Z ∧ y ∈ Z ∧ Z ⊆ U := by
  classical
  have hq : connectedComponent y
      = ⋂ s : {s : Set Y // IsClopen s ∧ y ∈ s}, (s : Set Y) := by
    first
      | exact connectedComponent_eq_iInter_isClopen y
      | exact connectedComponent_eq_iInter_isClopen
  have hc : IsCompact (Uᶜ) := hU.isClosed_compl.isCompact
  have he : Disjoint (Uᶜ) (⋂ s : {s : Set Y // IsClopen s ∧ y ∈ s}, (s : Set Y)) := by
    rw [← hq]
    exact Set.disjoint_left.mpr (fun z h1 h2 => h1 (h h2))
  obtain ⟨u, hu⟩ := hc.elim_finite_subfamily_closed
    (fun s : {s : Set Y // IsClopen s ∧ y ∈ s} => (s : Set Y))
    (fun s => s.2.1.isClosed) he
  refine ⟨⋂ s ∈ u, (s : Set Y), isClopen_biInter_finset (fun s _ => s.2.1), ?_, ?_⟩
  · simp only [Set.mem_iInter]
    exact fun s _ => s.2.2
  · intro z hz
    by_contra hzU
    exact Set.disjoint_left.mp hu hzU hz

theorem exists_nonpos {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hV : Continuous V)
    (hyp : ¬ ∃ p : Fin n → ℝ, IsLocalMin V p ∧ 0 < V p) {E : ℝ} {p : Fin n → ℝ}
    (hp : V p ≤ E)
    (hb : Bornology.IsBounded (connectedComponentIn {x | V x ≤ E} p)) :
    ∃ q, q ∈ connectedComponentIn {x | V x ≤ E} p ∧ V q ≤ 0 := by
  by_contra hcon
  have hpos : ∀ q, q ∈ connectedComponentIn {x | V x ≤ E} p → 0 < V q := by
    intro q hq
    by_contra h
    exact hcon ⟨q, hq, not_lt.mp h⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).1 hb
  have hS : IsClosed {x : Fin n → ℝ | V x ≤ E} := isClosed_le hV continuous_const
  obtain ⟨K, hKc, hK⟩ : ∃ K : Set (Fin n → ℝ), IsCompact K ∧
      ∀ x, x ∈ K ↔ (V x ≤ E ∧ x ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1)) :=
    ⟨{x | V x ≤ E} ∩ Metric.closedBall (0 : Fin n → ℝ) (r + 1),
      (isCompact_closedBall (0 : Fin n → ℝ) (r + 1)).inter_left hS, fun x => Iff.rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hpC : p ∈ connectedComponentIn {x | V x ≤ E} p := mem_connectedComponentIn hp
  have hball : ∀ x, x ∈ connectedComponentIn {x | V x ≤ E} p →
      x ∈ Metric.ball (0 : Fin n → ℝ) (r + 1) := fun x hx =>
    Metric.closedBall_subset_ball (by linarith) (hr hx)
  have hpK : p ∈ K := (hK p).2 ⟨hp, Metric.ball_subset_closedBall (hball p hpC)⟩
  have hcomp : ∀ z : K, z ∈ connectedComponent (⟨p, hpK⟩ : K) →
      (z : Fin n → ℝ) ∈ connectedComponentIn {x | V x ≤ E} p := by
    intro z hz
    have hpre : IsPreconnected
        ((Subtype.val : K → (Fin n → ℝ)) '' connectedComponent (⟨p, hpK⟩ : K)) :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hsub : ((Subtype.val : K → (Fin n → ℝ)) '' connectedComponent (⟨p, hpK⟩ : K))
        ⊆ connectedComponentIn {x | V x ≤ E} p := by
      apply hpre.subset_connectedComponentIn
      · exact ⟨⟨p, hpK⟩, mem_connectedComponent, rfl⟩
      · rintro _ ⟨a, _, rfl⟩
        exact ((hK a.1).1 a.2).1
    exact hsub ⟨z, hz, rfl⟩
  have hUo : IsOpen ({z : K | 0 < V (z : Fin n → ℝ)} ∩
      (Subtype.val : K → (Fin n → ℝ)) ⁻¹' Metric.ball (0 : Fin n → ℝ) (r + 1)) :=
    (isOpen_lt continuous_const (hV.comp continuous_subtype_val)).inter
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  obtain ⟨Z, hZ, hyZ, hZU⟩ := clopen_nhd (⟨p, hpK⟩ : K) _ hUo
    (fun z hz => ⟨hpos z (hcomp z hz), hball z (hcomp z hz)⟩)
  have hcont : ContinuousOn (fun z : K => V (z : Fin n → ℝ)) Z :=
    (hV.comp continuous_subtype_val).continuousOn
  obtain ⟨m, hmZ, hmin⟩ := hZ.isClosed.isCompact.exists_isMinOn ⟨_, hyZ⟩ hcont
  have hmin' : ∀ z ∈ Z, V (m : Fin n → ℝ) ≤ V (z : Fin n → ℝ) :=
    fun z hz => isMinOn_iff.mp hmin z hz
  obtain ⟨O, hO, hOZ⟩ := isOpen_induced_iff.mp hZ.isOpen
  have hmO : (m : Fin n → ℝ) ∈ O := by
    have h := hmZ
    rw [← hOZ] at h
    exact h
  have hmpos : 0 < V (m : Fin n → ℝ) := (hZU hmZ).1
  have hmball : (m : Fin n → ℝ) ∈ Metric.ball (0 : Fin n → ℝ) (r + 1) := (hZU hmZ).2
  have hmE : V (m : Fin n → ℝ) ≤ E := ((hK m.1).1 m.2).1
  have hnb : O ∩ Metric.ball (0 : Fin n → ℝ) (r + 1) ∈ nhds (m : Fin n → ℝ) :=
    (hO.inter Metric.isOpen_ball).mem_nhds ⟨hmO, hmball⟩
  have hev : ∀ᶠ x in nhds (m : Fin n → ℝ), V (m : Fin n → ℝ) ≤ V x := by
    filter_upwards [hnb] with x hx
    by_cases hxE : V x ≤ E
    · have hxK : x ∈ K := (hK x).2 ⟨hxE, Metric.ball_subset_closedBall hx.2⟩
      have hxZ : (⟨x, hxK⟩ : K) ∈ Z := by
        rw [← hOZ]
        exact hx.1
      exact hmin' _ hxZ
    · exact le_trans hmE (le_of_lt (not_le.mp hxE))
  have hloc : IsLocalMin V (m : Fin n → ℝ) := hev
  exact hyp ⟨m, hloc, hmpos⟩

theorem floor_exists {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hV : Continuous V)
    (hyp : ¬ ∃ p : Fin n → ℝ, IsLocalMin V p ∧ 0 < V p) {E : ℝ} {p : Fin n → ℝ}
    (hE : 0 < E) (hp : V p ≤ E)
    (hb : Bornology.IsBounded (connectedComponentIn {x | V x ≤ E} p)) :
    ∃ q, q ∈ connectedComponentIn {x | V x ≤ E} p ∧
      (∀ x ∈ connectedComponentIn {x | V x ≤ E} p, V q ≤ V x) ∧
      IsLocalMin V q ∧ V q ≤ 0 := by
  obtain ⟨a, haC, ha⟩ := exists_nonpos V hV hyp hp hb
  have hS : IsClosed {x : Fin n → ℝ | V x ≤ E} := isClosed_le hV continuous_const
  have hpC : p ∈ connectedComponentIn {x | V x ≤ E} p := mem_connectedComponentIn hp
  have hCpre : IsPreconnected (connectedComponentIn {x | V x ≤ E} p) :=
    isPreconnected_connectedComponentIn
  have hCS : connectedComponentIn {x | V x ≤ E} p ⊆ {x | V x ≤ E} :=
    connectedComponentIn_subset _ _
  have hcl : IsClosed (connectedComponentIn {x | V x ≤ E} p) := by
    apply isClosed_of_closure_subset
    exact hCpre.closure.subset_connectedComponentIn (subset_closure hpC)
      (closure_minimal hCS hS)
  have hcomp : IsCompact (connectedComponentIn {x | V x ≤ E} p) :=
    Metric.isCompact_of_isClosed_isBounded hcl hb
  obtain ⟨q, hqC, hqmin⟩ := hcomp.exists_isMinOn ⟨p, hpC⟩ hV.continuousOn
  have hq : ∀ x ∈ connectedComponentIn {x | V x ≤ E} p, V q ≤ V x :=
    fun x hx => isMinOn_iff.mp hqmin x hx
  have hq0 : V q ≤ 0 := le_trans (hq a haC) ha
  have hopen : IsOpen {x : Fin n → ℝ | V x < E} := isOpen_lt hV continuous_const
  have hqE : q ∈ {x : Fin n → ℝ | V x < E} := lt_of_le_of_lt hq0 hE
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen q hqE
  have hballpre : IsPreconnected (Metric.ball q ε) := (convex_ball q ε).isPreconnected
  have hunion : IsPreconnected
      (connectedComponentIn {x | V x ≤ E} p ∪ Metric.ball q ε) :=
    IsPreconnected.union q hqC (Metric.mem_ball_self hε) hCpre hballpre
  have hunionS : connectedComponentIn {x | V x ≤ E} p ∪ Metric.ball q ε
      ⊆ {x | V x ≤ E} := by
    intro x hx
    rcases hx with hx | hx
    · exact hCS hx
    · have h1 : V x < E := hsub hx
      exact le_of_lt h1
  have hunionC : connectedComponentIn {x | V x ≤ E} p ∪ Metric.ball q ε
      ⊆ connectedComponentIn {x | V x ≤ E} p :=
    hunion.subset_connectedComponentIn (Or.inl hpC) hunionS
  have hev : ∀ᶠ x in nhds q, V q ≤ V x := by
    filter_upwards [Metric.ball_mem_nhds q hε] with x hx
    exact hq x (hunionC (Or.inr hx))
  have hloc : IsLocalMin V q := hev
  exact ⟨q, hqC, hq, hloc, hq0⟩

theorem floor_of_no_dS (n : ℕ) (V : (Fin n → ℝ) → ℝ) (hV : Continuous V)
    (hyp : ¬ ∃ p : Fin n → ℝ, IsLocalMin V p ∧ 0 < V p) :
    EnclosedValleysHaveNonposFloor n V := by
  intro E p hE hp hb
  unfold valley at hb ⊢
  exact floor_exists V hV hyp hE hp hb

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  exact floor_of_no_dS w.n w.V w.V_smooth.continuous h

/-! The counterexample: one field in a bowl with positive floor, sitting at the bottom. -/

theorem bowl_smooth : ContDiff ℝ 2 (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) := by
  fun_prop

theorem bowl_fderiv :
    fderiv ℝ (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) (fun _ => 0) = 0 := by
  have hev : ∀ᶠ x in nhds (fun _ => 0 : Fin 1 → ℝ),
      (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) (fun _ => 0)
        ≤ (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) x := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    show (3 : ℝ) + (0 : ℝ) ^ 2 ≤ 3 + (x 0) ^ 2
    nlinarith [sq_nonneg (x 0)]
  have hloc : IsLocalMin (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) (fun _ => 0) := hev
  exact hloc.fderiv_eq_zero

theorem bowl_bounded : Bornology.IsBounded
    (valley (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) 3 (fun _ => 0)) := by
  refine (Set.finite_singleton (fun _ => 0 : Fin 1 → ℝ)).isBounded.subset ?_
  intro x hx
  unfold valley at hx
  have hx2 : (3 : ℝ) + (x 0) ^ 2 ≤ 3 := connectedComponentIn_subset _ _ hx
  have hsq : (x 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hx3 : x 0 = 0 := (pow_eq_zero_iff (two_ne_zero)).mp hsq
  rw [Set.mem_singleton_iff]
  funext i
  rw [Subsingleton.elim i 0]
  exact hx3

theorem bowl_fails :
    ¬ EnclosedValleysHaveNonposFloor 1 (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) := by
  intro h
  obtain ⟨q, _, _, _, hq⟩ := h 3 (fun _ => 0) (by norm_num) (by norm_num) bowl_bounded
  have h2 : (3 : ℝ) + (q 0) ^ 2 ≤ 0 := hq
  nlinarith [sq_nonneg (q 0)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 1, V := fun x => (3 : ℝ) + (x 0) ^ 2, V_smooth := bowl_smooth, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := ?_, friedmann := ?_ }, ?_⟩
  · intro t i
    show deriv (deriv (fun _ : ℝ => (0 : ℝ))) t
      + 3 * (1 : ℝ) * deriv (fun _ : ℝ => (0 : ℝ)) t
      + fderiv ℝ (fun x : Fin 1 → ℝ => (3 : ℝ) + (x 0) ^ 2) (fun _ => 0)
          (Pi.single i 1) = 0
    rw [bowl_fderiv]
    simp
  · intro t
    show 3 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2
      = (∑ _i : Fin 1, (deriv (fun _ : ℝ => (0 : ℝ)) t) ^ 2) / 2 + ((3 : ℝ) + (0 : ℝ) ^ 2)
    simp
  · intro h
    exact bowl_fails h
