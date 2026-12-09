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
/-- Total homogeneous free energy of the two condensates at state (P, T). -/
def twoFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- Stiffness of the neutral (superfluid) mode of a two-component condensate:
    the series combination of the species stiffnesses ρ/m. -/
def neutralStiffness (me mp ρe ρp : ℝ) : ℝ :=
  (ρe / me) * (ρp / mp) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → twoFree w P T ρe ρp ≤ twoFree w P T σe σp) ∧
      twoFree w P T ρe ρp < 0 ∧
      0 < neutralStiffness w.me w.mp ρe ρp ∧
      neutralStiffness w.me w.mp ρe ρp < ρp / w.mp

-- @@ Proof
lemma cond_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  unfold GLCondensed at h
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma opt {α β : ℝ} (hβ : 0 < β) (hα : α < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ glFree α β ρ < 0 ∧ ∀ σ : ℝ, glFree α β ρ ≤ glFree α β σ := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = -α / β := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact div_pos (neg_pos.mpr hα) hβ
  have hβne : β ≠ 0 := hβ.ne'
  have hmul : β * ρ = -α := by
    rw [hρdef]
    field_simp
  have hα' : α = -(β * ρ) := by linarith
  subst hα'
  refine ⟨ρ, hρ, ?_, ?_⟩
  · unfold glFree
    nlinarith [mul_pos hβ (mul_pos hρ hρ)]
  · intro σ
    unfold glFree
    nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

lemma neg_cond {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : GLCondensed α β := by
  unfold GLCondensed
  intro h
  obtain ⟨ρ, hρ, hf, _⟩ := opt hβ hα
  have h1 := h ρ hρ.le
  have h0 : glFree α β 0 = 0 := by unfold glFree; ring
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hαe := cond_neg (w.βe_pos P T) he
  have hαp := cond_neg (w.βp_pos P T) hp
  obtain ⟨ρe, hρe, hfe, hmine⟩ := opt (w.βe_pos P T) hαe
  obtain ⟨ρp, hρp, hfp, hminp⟩ := opt (w.βp_pos P T) hαp
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 < ρe / w.me := div_pos hρe w.me_pos
  have hb : 0 < ρp / w.mp := div_pos hρp hmp
  refine ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, ?_, ?_, ?_, ?_⟩
  · intro σe σp _ _
    unfold twoFree
    linarith [hmine σe, hminp σp]
  · unfold twoFree
    linarith
  · unfold neutralStiffness
    exact div_pos (mul_pos ha hb) (add_pos ha hb)
  · unfold neutralStiffness
    rw [div_lt_iff₀ (add_pos ha hb)]
    nlinarith [mul_pos hb hb]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, hmin, -, -, -⟩
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · apply neg_cond (w.βe_pos P T)
    by_contra hα
    push_neg at hα
    have h := hmin 0 ρp le_rfl hρp.le
    unfold twoFree glFree at h
    nlinarith [mul_nonneg hα hρe.le, mul_pos (w.βe_pos P T) (mul_pos hρe hρe)]
  · apply neg_cond (w.βp_pos P T)
    by_contra hα
    push_neg at hα
    have h := hmin ρe 0 hρe.le le_rfl
    unfold twoFree glFree at h
    nlinarith [mul_nonneg hα hρp.le, mul_pos (w.βp_pos P T) (mul_pos hρp hρp)]
