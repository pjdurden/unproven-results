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
/-- Neutral (gauge-invariant, "superfluid") stiffness of two London stiffnesses `a`, `b`. -/
def neutralStiff (a b : ℝ) : ℝ := a * b / (a + b)

/-- Far-field gradient-energy coefficient of a vortex with electron-pair winding `ne`,
    proton-pair winding `np` and enclosed flux `Φ` (units of h/2e); `a = ρe/me`, `b = ρp/mp`. -/
def vortexEnergy (a b : ℝ) (ne np : ℤ) (Φ : ℝ) : ℝ :=
  a * ((ne : ℝ) + Φ) ^ 2 + b * ((np : ℝ) - Φ) ^ 2

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αe P T) (w.βe P T) ρe ≤ glFree (w.αe P T) (w.βe P T) σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αp P T) (w.βp P T) ρp ≤ glFree (w.αp P T) (w.βp P T) σ) ∧
      0 < neutralStiff (ρe / w.me) (ρp / w.mp) ∧
      neutralStiff (ρe / w.me) (ρp / w.mp) < ρe / w.me ∧
      neutralStiff (ρe / w.me) (ρp / w.mp) < ρp / w.mp ∧
      ∀ ne np : ℤ,
        (∀ Φ : ℝ, neutralStiff (ρe / w.me) (ρp / w.mp) * ((ne : ℝ) + np) ^ 2
            ≤ vortexEnergy (ρe / w.me) (ρp / w.mp) ne np Φ) ∧
        (∃ Φ : ℝ, vortexEnergy (ρe / w.me) (ρp / w.mp) ne np Φ
            = neutralStiff (ρe / w.me) (ρp / w.mp) * ((ne : ℝ) + np) ^ 2) ∧
        (neutralStiff (ρe / w.me) (ρp / w.mp) * ((ne : ℝ) + np) ^ 2 = 0 ↔ ne + np = 0)

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  unfold GLCondensed at h
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  have e0 : glFree α β 0 = 0 := by simp [glFree]
  rw [e0]
  simp only [glFree]
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (by linarith) (sq_nonneg σ)
  linarith

lemma gl_min {α β ρ : ℝ} (hβ : 0 < β) (hρ : β * ρ = -α) (σ : ℝ) :
    glFree α β ρ ≤ glFree α β σ := by
  have hα : α = -(β * ρ) := by linarith
  subst hα
  simp only [glFree]
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

lemma gl_eq {α β : ℝ} (hβ : 0 < β) (hα : α < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ : ℝ, glFree α β ρ ≤ glFree α β σ := by
  have hβ' : β ≠ 0 := hβ.ne'
  refine ⟨-α / β, div_pos (neg_pos.mpr hα) hβ, ?_⟩
  have hρ : β * (-α / β) = -α := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [mul_comm]; exact div_mul_cancel₀ _ hβ')
  exact gl_min hβ hρ

lemma vortex_lb {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : κ * (a + b) = a * b)
    (x y Φ : ℝ) : κ * (x + y) ^ 2 ≤ a * (x + Φ) ^ 2 + b * (y - Φ) ^ 2 := by
  have hs : 0 < a + b := by linarith
  have h2 : κ * (a + b) * (x + y) ^ 2 = a * b * (x + y) ^ 2 := by rw [hκ]
  have key : (a + b) * (κ * (x + y) ^ 2) ≤ (a + b) * (a * (x + Φ) ^ 2 + b * (y - Φ) ^ 2) := by
    nlinarith [sq_nonneg ((a + b) * Φ + a * x - b * y)]
  first
    | exact le_of_mul_le_mul_left key hs
    | nlinarith [key, hs]

lemma vortex_all {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < neutralStiff a b ∧ neutralStiff a b < a ∧ neutralStiff a b < b ∧
      ∀ ne np : ℤ,
        (∀ Φ : ℝ, neutralStiff a b * ((ne : ℝ) + np) ^ 2 ≤ vortexEnergy a b ne np Φ) ∧
        (∃ Φ : ℝ, vortexEnergy a b ne np Φ = neutralStiff a b * ((ne : ℝ) + np) ^ 2) ∧
        (neutralStiff a b * ((ne : ℝ) + np) ^ 2 = 0 ↔ ne + np = 0) := by
  have hs : 0 < a + b := by linarith
  have hs' : a + b ≠ 0 := hs.ne'
  have hκ : neutralStiff a b * (a + b) = a * b := by
    unfold neutralStiff
    first
      | (field_simp; done)
      | (field_simp; ring)
      | exact div_mul_cancel₀ _ hs'
  have hκ0 : 0 < neutralStiff a b := by
    unfold neutralStiff
    exact div_pos (mul_pos ha hb) hs
  set κ := neutralStiff a b with hκdef
  refine ⟨hκ0, ?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h hs.le
    nlinarith [mul_pos ha ha]
  · by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h hs.le
    nlinarith [mul_pos hb hb]
  · intro ne np
    refine ⟨fun Φ => ?_, ?_, ?_⟩
    · unfold vortexEnergy
      exact vortex_lb ha hb hκ _ _ Φ
    · obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, (a + b) * Φ = b * (np : ℝ) - a * (ne : ℝ) :=
        ⟨(b * (np : ℝ) - a * (ne : ℝ)) / (a + b), by
          first
            | (field_simp; done)
            | (field_simp; ring)
            | exact mul_div_cancel₀ _ hs'⟩
      refine ⟨Φ, ?_⟩
      unfold vortexEnergy
      have h2 : κ * (a + b) * ((ne : ℝ) + np) ^ 2 = a * b * ((ne : ℝ) + np) ^ 2 := by
        rw [hκ]
      have hprod : (a + b) * (a * ((ne : ℝ) + Φ) ^ 2 + b * ((np : ℝ) - Φ) ^ 2
          - κ * ((ne : ℝ) + np) ^ 2) = 0 := by
        linear_combination ((a + b) * Φ + a * (ne : ℝ) - b * (np : ℝ)) * hΦ - h2
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · linarith
    · constructor
      · intro h
        have h3 : ((ne : ℝ) + np) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hκ0.ne'
        have h4 : (ne : ℝ) + np = 0 := by
          first
            | exact (pow_eq_zero_iff two_ne_zero).mp h3
            | nlinarith [sq_nonneg ((ne : ℝ) + np)]
            | simpa using h3
        exact_mod_cast h4
      · intro h
        have h4 : (ne : ℝ) + np = 0 := by exact_mod_cast h
        rw [h4]
        ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hce, hcp⟩
  have hαe := alpha_neg (w.βe_pos P T) hce
  have hαp := alpha_neg (w.βp_pos P T) hcp
  obtain ⟨ρe, hρe0, hρe⟩ := gl_eq (w.βe_pos P T) hαe
  obtain ⟨ρp, hρp0, hρp⟩ := gl_eq (w.βp_pos P T) hαp
  have ha : 0 < ρe / w.me := div_pos hρe0 w.me_pos
  have hb : 0 < ρp / w.mp := div_pos hρp0 (lt_trans w.me_pos w.me_lt_mp)
  obtain ⟨h1, h2, h3, h4⟩ := vortex_all ha hb
  exact ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe0, hρp0,
    fun σ _ => hρe σ, fun σ _ => hρp σ, h1, h2, h3, h4⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h
