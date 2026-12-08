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
/-- Equilibrium superfluid density of a condensate with GL coefficients `α`, `β`. -/
def condDensity (α β : ℝ) : ℝ := -α / β

/-- Condensation energy density gained by one condensate. -/
def condEnergy (α β : ℝ) : ℝ := α ^ 2 / (2 * β)

/-- Total homogeneous GL free energy of the electron and proton condensates. -/
def twoF (w : World) (P T σe σp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) σe + glFree (w.αp P T) (w.βp P T) σp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < condDensity (w.αe P T) (w.βe P T) ∧
    0 < condDensity (w.αp P T) (w.βp P T) ∧
    (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp →
      twoF w P T (condDensity (w.αe P T) (w.βe P T)) (condDensity (w.αp P T) (w.βp P T))
        ≤ twoF w P T σe σp) ∧
    twoF w P T (condDensity (w.αe P T) (w.βe P T)) (condDensity (w.αp P T) (w.βp P T))
      = -(condEnergy (w.αe P T) (w.βe P T) + condEnergy (w.αp P T) (w.βp P T)) ∧
    0 < condEnergy (w.αe P T) (w.βe P T) ∧
    0 < condEnergy (w.αp P T) (w.βp P T)

-- @@ Proof
lemma alpha_neg_of_condensed {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra ha
  push_neg at ha
  exact h (fun σ hσ => by
    show α * 0 + β / 2 * 0 ^ 2 ≤ α * σ + β / 2 * σ ^ 2
    nlinarith [mul_nonneg ha hσ, mul_nonneg hβ.le (sq_nonneg σ)])

lemma glFree_at_min {α β : ℝ} (hβ : β ≠ 0) :
    glFree α β (-α / β) = -(α ^ 2 / (2 * β)) := by
  unfold glFree
  field_simp <;> ring

lemma min_le {α β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    glFree α β (-α / β) ≤ glFree α β σ := by
  rw [glFree_at_min hβ.ne']
  unfold glFree
  have key : α * σ + β / 2 * σ ^ 2 + α ^ 2 / (2 * β) = β / 2 * (σ + α / β) ^ 2 := by
    field_simp <;> ring
  have hnn : 0 ≤ β / 2 * (σ + α / β) ^ 2 := by positivity
  linarith

lemma energy_pos {α β : ℝ} (ha : α < 0) (hβ : 0 < β) : 0 < α ^ 2 / (2 * β) := by
  have h2 : 0 < α ^ 2 := by nlinarith [mul_pos_of_neg_of_neg ha ha]
  exact div_pos h2 (by linarith)

lemma condensed_of_neg {α β : ℝ} (hβ : 0 < β) (ha : α < 0) : GLCondensed α β := by
  intro h
  have h1 := h (-α / β) (le_of_lt (div_pos (by linarith) hβ))
  rw [glFree_at_min hβ.ne'] at h1
  have h0 : glFree α β 0 = 0 := by simp [glFree]
  have := energy_pos ha hβ
  linarith

lemma neg_of_density_pos {α β : ℝ} (hβ : 0 < β) (h : 0 < -α / β) : α < 0 := by
  have e : -α / β * β = -α := div_mul_cancel₀ (-α) hβ.ne'
  have := mul_pos h hβ
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hbe := w.βe_pos P T
  have hbp := w.βp_pos P T
  have hae := alpha_neg_of_condensed hbe he
  have hap := alpha_neg_of_condensed hbp hp
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold condDensity; exact div_pos (by linarith) hbe
  · unfold condDensity; exact div_pos (by linarith) hbp
  · intro σe σp _ _
    unfold twoF condDensity
    linarith [min_le (α := w.αe P T) hbe σe, min_le (α := w.αp P T) hbp σp]
  · unfold twoF condDensity condEnergy
    rw [glFree_at_min hbe.ne', glFree_at_min hbp.ne']
    ring
  · unfold condEnergy; exact energy_pos hae hbe
  · unfold condEnergy; exact energy_pos hap hbp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w ⟨P, T, hP, hT, hL, hM, hde, hdp, _, _, _, _⟩
  have hbe := w.βe_pos P T
  have hbp := w.βp_pos P T
  unfold condDensity at hde hdp
  exact ⟨P, T, hP, hT, hL, hM,
    condensed_of_neg hbe (neg_of_density_pos hbe hde),
    condensed_of_neg hbp (neg_of_density_pos hbp hdp)⟩
