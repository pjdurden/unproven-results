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
/-- Equilibrium condensate density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Phase stiffness of the electron condensate, `ρe / me`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- Phase stiffness of the proton condensate, `ρp / mp`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- Far-field electric supercurrent around a vortex where the electron condensate
    (charge −1, stiffness `a`) winds `ge` times and the proton condensate
    (charge +1, stiffness `b`) winds `gp` times, with enclosed flux `Φ`
    (in flux-quantum units, e = ħ = 1). -/
def chargeCurrent (a b ge gp Φ : ℝ) : ℝ := -a * (ge + Φ) + b * (gp - Φ)

/-- `Φ` is the unique enclosed flux for which the far-field current vanishes. -/
def ScreeningFlux (a b ge gp Φ : ℝ) : Prop :=
  chargeCurrent a b ge gp Φ = 0 ∧ ∀ Φ' : ℝ, chargeCurrent a b ge gp Φ' = 0 → Φ' = Φ

/-- At megabar pressure and positive temperature, the elementary electron vortex
    and the elementary proton vortex each trap a uniquely determined, strictly
    fractional flux, and the two magnitudes add up to exactly one flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ Φe Φp : ℝ, ScreeningFlux (stiffE w P T) (stiffP w P T) 1 0 Φe ∧
      ScreeningFlux (stiffE w P T) (stiffP w P T) 0 1 Φp ∧
      -1 < Φe ∧ Φe < 0 ∧ 0 < Φp ∧ Φp < 1 ∧ Φp - Φe = 1

-- @@ Proof
lemma density_pos {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) :
    0 < eqDensity α β := by
  unfold GLCondensed at h
  push_neg at h
  obtain ⟨σ, hσ, hlt⟩ := h
  unfold glFree at hlt
  have hα : α < 0 := by
    by_contra hα
    push_neg at hα
    nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]
  unfold eqDensity
  have hx : 0 < -α / β := div_pos (by linarith) hβ
  exact lt_of_lt_of_le hx (le_max_right _ _)

lemma screening_exists {a b : ℝ} (ge gp : ℝ) (hs : 0 < a + b) :
    ScreeningFlux a b ge gp ((b * gp - a * ge) / (a + b)) := by
  have hne : a + b ≠ 0 := ne_of_gt hs
  have hΦ : (b * gp - a * ge) / (a + b) * (a + b) = b * gp - a * ge := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
  unfold ScreeningFlux
  refine ⟨?_, ?_⟩
  · unfold chargeCurrent
    linear_combination -hΦ
  · intro Φ' h'
    unfold chargeCurrent at h'
    have hm : (Φ' - (b * gp - a * ge) / (a + b)) * (a + b) = 0 := by
      linear_combination -h' - hΦ
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · exact absurd h hne

lemma flux_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ Φe Φp : ℝ, ScreeningFlux a b 1 0 Φe ∧ ScreeningFlux a b 0 1 Φp ∧
      -1 < Φe ∧ Φe < 0 ∧ 0 < Φp ∧ Φp < 1 ∧ Φp - Φe = 1 := by
  have hs : 0 < a + b := by linarith
  have hne : a + b ≠ 0 := ne_of_gt hs
  have hE : (b * 0 - a * 1) / (a + b) * (a + b) = b * 0 - a * 1 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
  have hP : (b * 1 - a * 0) / (a + b) * (a + b) = b * 1 - a * 0 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
  refine ⟨(b * 0 - a * 1) / (a + b), (b * 1 - a * 0) / (a + b),
    screening_exists 1 0 hs, screening_exists 0 1 hs, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h hs.le
    linarith
  · by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h hs.le
    linarith
  · by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h hs.le
    linarith
  · by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h hs.le
    linarith
  · have hm : ((b * 1 - a * 0) / (a + b) - (b * 0 - a * 1) / (a + b) - 1) * (a + b) = 0 := by
      linear_combination hP - hE
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · exact absurd h hne

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, _, _, he, hp⟩
  have ha : 0 < stiffE w P T := by
    unfold stiffE
    exact div_pos (density_pos (w.βe_pos P T) he) w.me_pos
  have hb : 0 < stiffP w P T := by
    unfold stiffP
    exact div_pos (density_pos (w.βp_pos P T) hp) (lt_trans w.me_pos w.me_lt_mp)
  unfold Result
  exact ⟨P, T, hP, hT, flux_pair ha hb⟩

lemma eqDensity_neg_one : eqDensity (-1) 1 = 1 := by
  unfold eqDensity
  rw [max_eq_right (by norm_num : (0:ℝ) ≤ -(-1) / 1)]
  norm_num

lemma eqDensity_one_one : eqDensity 1 1 = 0 := by
  unfold eqDensity
  rw [max_eq_left (by norm_num : -(1:ℝ) / 1 ≤ 0)]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 2, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, -, -, Φe, Φp, hSe, -, hlow, -⟩
  unfold ScreeningFlux at hSe
  have h1 := hSe.1
  change chargeCurrent (eqDensity (-1) 1 / 1) (eqDensity 1 1 / 2) 1 0 Φe = 0 at h1
  rw [eqDensity_neg_one, eqDensity_one_one] at h1
  unfold chargeCurrent at h1
  norm_num at h1
  linarith
