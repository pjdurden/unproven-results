-- @@ Hyp
/-- Homogeneous Ginzburg–Landau free-energy density of one condensate with
    superfluid density `ρ = |ψ|² ≥ 0`: `f(ρ) = α ρ + (β/2) ρ²`. -/
def glFree (α β ρ : ℝ) : ℝ := α * ρ + β / 2 * ρ ^ 2

/-- A species is condensed (has a nonzero order parameter in equilibrium) when the
    uncondensed state `ρ = 0` does not minimise its GL free energy on `ρ ≥ 0`. -/
def GLCondensed (α β : ℝ) : Prop :=
  ¬ ∀ σ : ℝ, 0 ≤ σ → glFree α β 0 ≤ glFree α β σ

/-- A model of dense hydrogen as a function of pressure `P` (Pa) and temperature `T` (K).
    There are two charged species: electrons (charge −e, mass `me`) and protons
    (charge +e, mass `mp`). Each can form a Cooper-pair condensate, described by
    Ginzburg–Landau coefficients that depend on the thermodynamic state (in the
    Babaev–Sudbø–Ashcroft model the two condensates couple only through the
    shared gauge field, so their homogeneous free energies are separate).
    Whether the protons form a liquid (no crystalline order) and whether the
    system is metallic are left free. -/
structure World : Type where
  αe : ℝ → ℝ → ℝ
  βe : ℝ → ℝ → ℝ
  αp : ℝ → ℝ → ℝ
  βp : ℝ → ℝ → ℝ
  βe_pos : ∀ P T, 0 < βe P T
  βp_pos : ∀ P T, 0 < βp P T
  me : ℝ
  mp : ℝ
  me_pos : 0 < me
  me_lt_mp : me < mp
  isLiquid : ℝ → ℝ → Prop
  isMetal : ℝ → ℝ → Prop

/-- The claim: at megabar pressure (≥ 1 Mbar = 10¹¹ Pa) and some positive
    temperature, hydrogen is a metallic liquid in which electrons and protons
    are both condensed at once. That is a two-component quantum liquid that is
    both a superconductor and a superfluid. -/
def Hypothesis (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    GLCondensed (w.αe P T) (w.βe P T) ∧ GLCondensed (w.αp P T) (w.βp P T)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True },
          1e11, 1, le_refl _, one_pos, trivial, trivial, ?_, ?_⟩ <;>
  · intro h
    have := h 1 (by norm_num)
    simp [glFree] at this
    norm_num at this

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

-- @@ Stmt
/-- `ρ` is the equilibrium density of a condensate whose pairs (mass `2 m`) all move at
    velocity `v`: it minimises the GL free energy plus the kinetic energy
    `(1/2) (2 m) v² ρ` over all densities `≥ 0`. -/
def FlowDensity (α β m v ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ →
    glFree α β ρ + m * v ^ 2 * ρ ≤ glFree α β σ + m * v ^ 2 * σ

/-- A uniform flow at pressure `P` and temperature `T`: electron pairs move at `ve` with
    density `ρe`, proton pairs move at `vp` with density `ρp`, both in equilibrium. -/
def IsFlow (w : World) (P T ve vp ρe ρp : ℝ) : Prop :=
  FlowDensity (w.αe P T) (w.βe P T) w.me ve ρe ∧
    FlowDensity (w.αp P T) (w.βp P T) w.mp vp ρp

/-- Electric current density (unit `e = 1`): proton pairs carry `+2`, electron pairs `-2`. -/
def chargeCurrent (ve vp ρe ρp : ℝ) : ℝ := 2 * (ρp * vp - ρe * ve)

/-- Mass current density: pairs have masses `2 me` and `2 mp`. -/
def massCurrent (w : World) (ve vp ρe ρp : ℝ) : ℝ :=
  2 * w.me * (ρe * ve) + 2 * w.mp * (ρp * vp)

/-- Mass currents that can flow with zero electric current. -/
def neutralMassCurrents (w : World) (P T : ℝ) : Set ℝ :=
  {J | ∃ ve vp ρe ρp : ℝ, IsFlow w P T ve vp ρe ρp ∧
    chargeCurrent ve vp ρe ρp = 0 ∧ J = massCurrent w ve vp ρe ρp}

/-- Electric currents that can flow. -/
def chargeCurrents (w : World) (P T : ℝ) : Set ℝ :=
  {I | ∃ ve vp ρe ρp : ℝ, IsFlow w P T ve vp ρe ρp ∧
    I = chargeCurrent ve vp ρe ρp}

/-- Some megabar metallic liquid state has a positive largest charge-free mass current `M`
    and a largest electric current `Q` with `M ≤ (me + mp) / 2 * Q` (unit `e = 1`).
    In every flow reaching `M`, at least one species has exactly 2/3 of its rest density,
    and the bound is an equality exactly when both species do. -/
def Result (w : World) : Prop :=
  ∃ P T M Q : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < M ∧
    IsGreatest (neutralMassCurrents w P T) M ∧
    IsGreatest (chargeCurrents w P T) Q ∧
    M ≤ (w.me + w.mp) / 2 * Q ∧
    ∀ ve vp ρe ρp n₁ n₂ : ℝ,
      IsFlow w P T ve vp ρe ρp → IsFlow w P T 0 0 n₁ n₂ →
      chargeCurrent ve vp ρe ρp = 0 → massCurrent w ve vp ρe ρp = M →
        (ρe = 2 / 3 * n₁ ∨ ρp = 2 / 3 * n₂) ∧
        (M = (w.me + w.mp) / 2 * Q ↔ (ρe = 2 / 3 * n₁ ∧ ρp = 2 / 3 * n₂))

-- @@ Proof
theorem alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hn
  push_neg at hn
  apply h
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hn hσ, mul_nonneg hβ.le (sq_nonneg σ)]

theorem pos_of_mul {a b : ℝ} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  by_contra hn
  push_neg at hn
  nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hn)]

theorem flow_of_eq {α β m v ρ : ℝ} (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (h : β * ρ = -α - m * v ^ 2) : FlowDensity α β m v ρ := by
  refine ⟨hρ, fun σ _ => ?_⟩
  have h1 : α = -(β * ρ) - m * v ^ 2 := by linarith
  unfold glFree
  rw [h1]
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

theorem flow_eq {α β m v ρ : ℝ} (hβ : 0 < β) (h : FlowDensity α β m v ρ)
    (hρ : 0 < ρ) : β * ρ = -α - m * v ^ 2 := by
  have h0 := h.2 0 le_rfl
  have hc : α + m * v ^ 2 < 0 := by
    by_contra hc
    push_neg at hc
    unfold glFree at h0
    nlinarith [mul_nonneg hc hρ.le, mul_pos hβ (mul_pos hρ hρ)]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, β * s = -(α + m * v ^ 2) :=
    ⟨β⁻¹ * (-(α + m * v ^ 2)), mul_inv_cancel_left₀ hβ.ne' _⟩
  have hs0 : 0 < s := pos_of_mul hβ (by rw [hs]; linarith)
  have h1 := h.2 s hs0.le
  unfold glFree at h1
  have hα : α = -(β * s) - m * v ^ 2 := by linarith
  have h2 : β * (ρ - s) ^ 2 ≤ 0 := by
    rw [hα] at h1
    nlinarith [h1]
  have h3 : (ρ - s) ^ 2 = 0 := by
    by_contra hq
    have hp : 0 < (ρ - s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq)
    have := mul_pos hβ hp
    linarith
  have h4 : ρ - s = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
  have h5 : ρ = s := by linarith
  rw [h5]
  linarith

theorem flow_neg {α β m v ρ : ℝ} (h : FlowDensity α β m v ρ) :
    FlowDensity α β m (-v) ρ := by
  unfold FlowDensity
  rw [neg_sq]
  exact h

theorem rest_pos {α β m n : ℝ} (hβ : 0 < β) (hα : α < 0)
    (hn : FlowDensity α β m 0 n) : 0 < n := by
  refine lt_of_le_of_ne hn.1 ?_
  intro h0
  obtain ⟨s, hs⟩ : ∃ s : ℝ, β * s = -α :=
    ⟨β⁻¹ * (-α), mul_inv_cancel_left₀ hβ.ne' _⟩
  have hs0 : 0 < s := pos_of_mul hβ (by rw [hs]; linarith)
  have h1 := hn.2 s hs0.le
  rw [← h0] at h1
  unfold glFree at h1
  have h2 : β * s * s = -α * s := by rw [hs]
  nlinarith [mul_pos hs0 (neg_pos.mpr hα), h2]

/-- The full current law of one condensed species. -/
theorem species {α β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hα : α < 0) :
    ∃ J : ℝ, 0 < J ∧
      (∀ v ρ : ℝ, FlowDensity α β m v ρ → ρ * v ≤ J) ∧
      (∀ j : ℝ, 0 ≤ j → j ≤ J → ∃ v ρ : ℝ, FlowDensity α β m v ρ ∧ ρ * v = j) ∧
      (∀ v ρ n : ℝ, FlowDensity α β m v ρ → FlowDensity α β m 0 n → 0 < ρ * v →
        (ρ * v = J ↔ ρ = 2 / 3 * n)) := by
  have h3m : 0 < 3 * m := by linarith
  obtain ⟨u, hu, hu2⟩ : ∃ u : ℝ, 0 < u ∧ 3 * m * u ^ 2 = -α := by
    have hpos : 0 < (3 * m)⁻¹ * (-α) := mul_pos (inv_pos.mpr h3m) (by linarith)
    refine ⟨Real.sqrt ((3 * m)⁻¹ * (-α)), Real.sqrt_pos.mpr hpos, ?_⟩
    rw [Real.sq_sqrt hpos.le]
    exact mul_inv_cancel_left₀ h3m.ne' _
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, β * J = 2 * m * u ^ 3 :=
    ⟨β⁻¹ * (2 * m * u ^ 3), mul_inv_cancel_left₀ hβ.ne' _⟩
  have hJ0 : 0 < J := pos_of_mul hβ (by rw [hJ]; positivity)
  have key : ∀ v ρ : ℝ, FlowDensity α β m v ρ → 0 < ρ * v →
      0 < v ∧ β * ρ = m * (3 * u ^ 2 - v ^ 2) := by
    intro v ρ h hp
    have hρ : 0 < ρ := by
      refine lt_of_le_of_ne h.1 ?_
      intro h0
      rw [← h0, zero_mul] at hp
      exact lt_irrefl _ hp
    have hv : 0 < v := pos_of_mul hρ hp
    refine ⟨hv, ?_⟩
    have h1 := flow_eq hβ h hρ
    linear_combination h1 - hu2
  have hid : ∀ v ρ : ℝ, FlowDensity α β m v ρ → 0 < ρ * v →
      β * (J - ρ * v) = m * ((v - u) ^ 2 * (v + 2 * u)) := by
    intro v ρ h hp
    obtain ⟨_, he⟩ := key v ρ h hp
    linear_combination hJ - v * he
  refine ⟨J, hJ0, ?_, ?_, ?_⟩
  · intro v ρ h
    by_cases hp : 0 < ρ * v
    · obtain ⟨hv, _⟩ := key v ρ h hp
      have h1 := hid v ρ h hp
      have h2 : 0 ≤ m * ((v - u) ^ 2 * (v + 2 * u)) :=
        mul_nonneg hm.le (mul_nonneg (sq_nonneg _) (by linarith))
      by_contra hn
      push_neg at hn
      have h3 := mul_pos hβ (sub_pos.mpr hn)
      nlinarith [h1, h2, h3]
    · push_neg at hp
      linarith
  · intro j hj0 hjJ
    have hJu : β⁻¹ * (m * (3 * u ^ 2 - u ^ 2)) * u = J := by
      have h1 : β⁻¹ * (β * J) = J := inv_mul_cancel_left₀ hβ.ne' J
      rw [← h1, hJ]
      ring
    have hc : ContinuousOn (fun v : ℝ => β⁻¹ * (m * (3 * u ^ 2 - v ^ 2)) * v)
        (Set.Icc 0 u) := Continuous.continuousOn (by fun_prop)
    have hj : j ∈ Set.Icc ((fun v : ℝ => β⁻¹ * (m * (3 * u ^ 2 - v ^ 2)) * v) 0)
        ((fun v : ℝ => β⁻¹ * (m * (3 * u ^ 2 - v ^ 2)) * v) u) := by
      refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · show β⁻¹ * (m * (3 * u ^ 2 - (0 : ℝ) ^ 2)) * 0 ≤ j
        rw [mul_zero]
        exact hj0
      · show j ≤ β⁻¹ * (m * (3 * u ^ 2 - u ^ 2)) * u
        rw [hJu]
        exact hjJ
    obtain ⟨v, ⟨hv0, hvu⟩, hv⟩ := intermediate_value_Icc hu.le hc hj
    have hv' : β⁻¹ * (m * (3 * u ^ 2 - v ^ 2)) * v = j := hv
    refine ⟨v, β⁻¹ * (m * (3 * u ^ 2 - v ^ 2)), flow_of_eq hβ ?_ ?_, hv'⟩
    · have h2 : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv0 hvu 2
      have h3 : 0 ≤ 3 * u ^ 2 - v ^ 2 := by nlinarith [sq_nonneg u]
      exact mul_nonneg (inv_pos.mpr hβ).le (mul_nonneg hm.le h3)
    · rw [mul_inv_cancel_left₀ hβ.ne']
      linear_combination hu2
  · intro v ρ n h hn hp
    obtain ⟨hv, he⟩ := key v ρ h hp
    have hI := hid v ρ h hp
    have hne := flow_eq hβ hn (rest_pos hβ hα hn)
    constructor
    · intro hJe
      have h0 : m * ((v - u) ^ 2 * (v + 2 * u)) = 0 := by
        rw [← hI, hJe, sub_self, mul_zero]
      have h5 : (v - u) ^ 2 = 0 := by
        by_contra hq
        have h6 : 0 < (v - u) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq)
        have h7 : 0 < m * ((v - u) ^ 2 * (v + 2 * u)) :=
          mul_pos hm (mul_pos h6 (by linarith))
        linarith
      have h8 : v - u = 0 := (pow_eq_zero_iff two_ne_zero).mp h5
      have hvu : v = u := by linarith
      apply mul_left_cancel₀ hβ.ne'
      rw [he, hvu]
      linear_combination (-(2 / 3 : ℝ)) * hne + (2 / 3 : ℝ) * hu2
    · intro hr
      have h7 : m * ((v - u) * (v + u)) = 0 := by
        linear_combination he - β * hr - (2 / 3 : ℝ) * hne + (2 / 3 : ℝ) * hu2
      have hvu : v = u := by
        rcases mul_eq_zero.mp h7 with h8 | h8
        · exact absurd h8 hm.ne'
        · rcases mul_eq_zero.mp h8 with h9 | h9
          · linarith
          · linarith
      have h10 : β * (J - ρ * v) = 0 := by
        rw [hI, hvu]
        ring
      rcases mul_eq_zero.mp h10 with h11 | h11
      · exact absurd h11 hβ.ne'
      · linarith

theorem charge_zero {ve vp ρe ρp : ℝ} (hc : chargeCurrent ve vp ρe ρp = 0) :
    ρp * vp = ρe * ve := by
  unfold chargeCurrent at hc
  linarith

theorem mass_neutral (w : World) {ve vp ρe ρp : ℝ}
    (hc : chargeCurrent ve vp ρe ρp = 0) :
    massCurrent w ve vp ρe ρp = 2 * (w.me + w.mp) * (ρe * ve) := by
  have h := charge_zero hc
  unfold massCurrent
  linear_combination 2 * w.mp * h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hl, hm, he, hp⟩
  have hme : 0 < w.me := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hS : 0 < w.me + w.mp := by linarith
  have h2S : 0 < 2 * (w.me + w.mp) := by linarith
  obtain ⟨Je, hJe, be, ee, ie⟩ :=
    species (w.βe_pos P T) hme (alpha_neg (w.βe_pos P T) he)
  obtain ⟨Jp, hJp, bp, ep, ip⟩ :=
    species (w.βp_pos P T) hmp (alpha_neg (w.βp_pos P T) hp)
  have hmin : 0 < min Je Jp := lt_min hJe hJp
  have hL : min Je Jp ≤ Je := min_le_left _ _
  have hR : min Je Jp ≤ Jp := min_le_right _ _
  refine ⟨P, T, 2 * (w.me + w.mp) * min Je Jp, 2 * (Je + Jp), hP, hT, hl, hm,
    mul_pos h2S hmin, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨ve, ρe, h1, h2⟩ := ee _ hmin.le hL
      obtain ⟨vp, ρp, h3, h4⟩ := ep _ hmin.le hR
      refine ⟨ve, vp, ρe, ρp, ⟨h1, h3⟩, ?_, ?_⟩
      · unfold chargeCurrent
        linear_combination 2 * h4 - 2 * h2
      · unfold massCurrent
        linear_combination (-2 * w.me) * h2 - 2 * w.mp * h4
    · rintro J ⟨ve, vp, ρe, ρp, ⟨h1, h3⟩, hc, hJ⟩
      have a := be ve ρe h1
      have b := bp vp ρp h3
      have e1 := charge_zero hc
      have hle : ρe * ve ≤ min Je Jp := le_min a (by rw [← e1]; exact b)
      rw [hJ, mass_neutral w hc]
      exact mul_le_mul_of_nonneg_left hle h2S.le
  · refine ⟨?_, ?_⟩
    · obtain ⟨ve, ρe, h1, h2⟩ := ee Je hJe.le le_rfl
      obtain ⟨vp, ρp, h3, h4⟩ := ep Jp hJp.le le_rfl
      refine ⟨-ve, vp, ρe, ρp, ⟨flow_neg h1, h3⟩, ?_⟩
      unfold chargeCurrent
      linear_combination (-2 : ℝ) * h2 - 2 * h4
    · rintro I ⟨ve, vp, ρe, ρp, ⟨h1, h3⟩, hI⟩
      have a := be (-ve) ρe (flow_neg h1)
      have b := bp vp ρp h3
      rw [hI]
      unfold chargeCurrent
      nlinarith [a, b]
  · nlinarith [mul_le_mul_of_nonneg_left hL hS.le, mul_le_mul_of_nonneg_left hR hS.le]
  · rintro ve vp ρe ρp n₁ n₂ ⟨h1, h3⟩ ⟨hn, hq⟩ hc hM
    have e1 := charge_zero hc
    rw [mass_neutral w hc] at hM
    have hj : ρe * ve = min Je Jp := mul_left_cancel₀ h2S.ne' hM
    have hj' : ρp * vp = min Je Jp := e1.trans hj
    have Ie := ie ve ρe n₁ h1 hn (by rw [hj]; exact hmin)
    have Ip := ip vp ρp n₂ h3 hq (by rw [hj']; exact hmin)
    rw [hj] at Ie
    rw [hj'] at Ip
    refine ⟨?_, ?_⟩
    · rcases min_choice Je Jp with h | h
      · exact Or.inl (Ie.mp h)
      · exact Or.inr (Ip.mp h)
    · constructor
      · intro hs
        have h5 : (w.me + w.mp) * (2 * min Je Jp - (Je + Jp)) = 0 := by
          linear_combination hs
        rcases mul_eq_zero.mp h5 with h | h
        · exact absurd h hS.ne'
        · exact ⟨Ie.mp (by linarith), Ip.mp (by linarith)⟩
      · rintro ⟨a, b⟩
        have x := Ie.mpr a
        have y := Ip.mpr b
        linear_combination (w.me + w.mp) * x + (w.me + w.mp) * y

/-- A species that carries a nonzero current is condensed. -/
theorem condensed_of_current {α β m v ρ : ℝ} (hm : 0 < m)
    (h : FlowDensity α β m v ρ) (hp : 0 < ρ * v) : GLCondensed α β := by
  intro hg
  have a := hg ρ h.1
  have b := h.2 0 le_rfl
  have hρ : 0 < ρ := by
    refine lt_of_le_of_ne h.1 ?_
    intro h0
    rw [← h0, zero_mul] at hp
    exact lt_irrefl _ hp
  have hv : 0 < v := pos_of_mul hρ hp
  have hk : 0 < m * v ^ 2 * ρ := mul_pos (mul_pos hm (pow_pos hv 2)) hρ
  rw [mul_zero] at b
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, M, Q, hP, hT, hl, hm, hM,
    ⟨⟨ve, vp, ρe, ρp, ⟨h1, h3⟩, hc, hJ⟩, _⟩, _⟩
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have h2S : 0 < 2 * (w.me + w.mp) := by
    have := w.me_pos
    linarith
  rw [mass_neutral w hc] at hJ
  have hpos : 0 < ρe * ve := pos_of_mul h2S (by rw [← hJ]; exact hM)
  have hpos' : 0 < ρp * vp := by
    rw [charge_zero hc]
    exact hpos
  exact ⟨P, T, hP, hT, hl, hm, condensed_of_current w.me_pos h1 hpos,
    condensed_of_current hmp h3 hpos'⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  intro hR
  obtain ⟨P, T, _, _, _, _, _, hp⟩ := reverse _ hR
  apply hp
  intro σ hσ
  show glFree 1 1 0 ≤ glFree 1 1 σ
  unfold glFree
  nlinarith [sq_nonneg σ]
