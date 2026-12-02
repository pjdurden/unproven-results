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
/-- Total homogeneous GL free energy of the electron and proton condensates at (P, T). -/
def totalFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- At some megabar, positive-temperature, metallic liquid state, the global minimiser of
    the total free energy has both densities strictly positive and strictly beats every
    single-condensate (electron-only or proton-only) state. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → totalFree w P T ρe ρp ≤ totalFree w P T σe σp) ∧
      (∀ σ : ℝ, 0 ≤ σ →
        totalFree w P T ρe ρp < totalFree w P T σ 0 ∧
        totalFree w P T ρe ρp < totalFree w P T 0 σ)

-- @@ Proof
lemma glFree_at_zero (α β : ℝ) : glFree α β 0 = 0 := by
  simp [glFree]

lemma alpha_neg_of_condensed {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  simp only [glFree]
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma gl_min_exists {α β : ℝ} (hβ : 0 < β) (hα : α < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ glFree α β ρ < 0 ∧ ∀ σ : ℝ, glFree α β ρ ≤ glFree α β σ := by
  have hρ : β * (-α / β) = -α := by field_simp
  have hpos : 0 < -α / β := div_pos (by linarith) hβ
  generalize -α / β = ρ at hρ hpos
  have h2 : α * ρ = -(β * ρ) * ρ := by rw [hρ]; ring
  refine ⟨ρ, hpos, ?_, ?_⟩
  · simp only [glFree]
    nlinarith [h2, mul_pos hβ (mul_pos hpos hpos)]
  · intro σ
    have h3 : α * σ = -(β * ρ) * σ := by rw [hρ]; ring
    simp only [glFree]
    nlinarith [h2, h3, mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w
  rintro ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hae := alpha_neg_of_condensed (w.βe_pos P T) he
  have hap := alpha_neg_of_condensed (w.βp_pos P T) hp
  obtain ⟨ρe, hρe, hfe, hme⟩ := gl_min_exists (w.βe_pos P T) hae
  obtain ⟨ρp, hρp, hfp, hmp⟩ := gl_min_exists (w.βp_pos P T) hap
  refine ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, ?_, ?_⟩
  · intro σe σp _ _
    unfold totalFree
    linarith [hme σe, hmp σp]
  · intro σ _
    unfold totalFree
    have z1 := glFree_at_zero (w.αe P T) (w.βe P T)
    have z2 := glFree_at_zero (w.αp P T) (w.βp P T)
    constructor <;> linarith [hme σ, hmp σ]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w
  rintro ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, _, hs⟩
  have z1 := glFree_at_zero (w.αe P T) (w.βe P T)
  have z2 := glFree_at_zero (w.αp P T) (w.βp P T)
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · intro h
    have h1 := (hs ρp hρp.le).2
    unfold totalFree at h1
    have h2 := h ρe hρe.le
    linarith
  · intro h
    have h1 := (hs ρe hρe.le).1
    unfold totalFree at h1
    have h2 := h ρp hρp.le
    linarith
