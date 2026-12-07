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
/-- Joint homogeneous GL free energy of the electron and proton condensates. -/
def F2 (w : World) (P T x y : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) x + glFree (w.αp P T) (w.βp P T) y

/-- Phase stiffness of the neutral (gauge-decoupled, superfluid) mode of a
    two-component charged condensate with component stiffnesses ρe/me and ρp/mp. -/
def neutralStiffness (me mp ρe ρp : ℝ) : ℝ :=
  (ρe / me) * (ρp / mp) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≠ ρe ∨ y ≠ ρp) →
        F2 w P T ρe ρp < F2 w P T x y) ∧
      0 < neutralStiffness w.me w.mp ρe ρp ∧
      neutralStiffness w.me w.mp ρe ρp < ρe / w.me ∧
      neutralStiffness w.me w.mp ρe ρp < ρp / w.mp

-- @@ Proof
lemma condensed_ground (α β : ℝ) (hβ : 0 < β) (h : GLCondensed α β) :
    ∃ ρ, 0 < ρ ∧ ∀ σ, glFree α β σ = glFree α β ρ + β / 2 * (σ - ρ) ^ 2 := by
  have hα : α < 0 := by
    by_contra hc
    push_neg at hc
    apply h
    intro σ hσ
    unfold glFree
    nlinarith [mul_nonneg hc hσ, mul_nonneg hβ.le (sq_nonneg σ)]
  refine ⟨-α / β, div_pos (neg_pos.mpr hα) hβ, ?_⟩
  have key : α + β * (-α / β) = 0 := by
    have hc : β * (-α / β) = -α := by
      first
        | exact mul_div_cancel₀ (-α) hβ.ne'
        | field_simp
        | (field_simp; ring)
    linarith
  intro σ
  unfold glFree
  linear_combination (σ - -α / β) * key

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨P, T, hP, hT, hL, hM, he, hp⟩ := h
  obtain ⟨ρe, hρe, Fe⟩ := condensed_ground _ _ (w.βe_pos P T) he
  obtain ⟨ρp, hρp, Fp⟩ := condensed_ground _ _ (w.βp_pos P T) hp
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 < ρe / w.me := div_pos hρe hme
  have hb : 0 < ρp / w.mp := div_pos hρp hmp
  have hab := add_pos ha hb
  refine ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, ?_, ?_, ?_, ?_⟩
  · intro x y _ _ hne
    unfold F2
    rw [Fe x, Fp y]
    have hbe := w.βe_pos P T
    have hbp := w.βp_pos P T
    rcases hne with hne | hne
    · have hs : 0 < (x - ρe) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
      nlinarith [mul_pos hbe hs, mul_nonneg hbp.le (sq_nonneg (y - ρp))]
    · have hs : 0 < (y - ρp) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
      nlinarith [mul_pos hbp hs, mul_nonneg hbe.le (sq_nonneg (x - ρe))]
  · unfold neutralStiffness
    exact div_pos (mul_pos ha hb) hab
  · unfold neutralStiffness
    first
      | rw [div_lt_iff₀ hab]
      | rw [div_lt_iff hab]
    nlinarith [mul_pos ha ha]
  · unfold neutralStiffness
    first
      | rw [div_lt_iff₀ hab]
      | rw [div_lt_iff hab]
    nlinarith [mul_pos hb hb]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h
