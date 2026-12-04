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
/-- Total homogeneous free energy of the electron and proton condensates. -/
def twoFluidFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      ∀ σ : ℝ, 0 ≤ σ →
        twoFluidFree w P T ρe ρp < twoFluidFree w P T σ 0 ∧
        twoFluidFree w P T ρe ρp < twoFluidFree w P T 0 σ

-- @@ Proof
lemma neg_of_cond (α β : ℝ) (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (half_pos hβ).le (sq_nonneg σ)
  have h0 : α * 0 + β / 2 * (0:ℝ) ^ 2 = 0 := by ring
  linarith

lemma min_lemma (α β ρ σ : ℝ) (hβ : 0 < β) (hb : β * ρ = -α) :
    glFree α β ρ ≤ glFree α β σ := by
  have hα : α = -(β * ρ) := by linarith
  have key : glFree α β σ - glFree α β ρ = β / 2 * (σ - ρ) ^ 2 := by
    unfold glFree; rw [hα]; ring
  have : 0 ≤ β / 2 * (σ - ρ) ^ 2 := mul_nonneg (half_pos hβ).le (sq_nonneg _)
  linarith

lemma neg_lemma (α β ρ : ℝ) (hβ : 0 < β) (hb : β * ρ = -α) (hρ : 0 < ρ) :
    glFree α β ρ < 0 := by
  have hα : α = -(β * ρ) := by linarith
  have key : glFree α β ρ = -(β / 2 * ρ ^ 2) := by
    unfold glFree; rw [hα]; ring
  have : 0 < β / 2 * ρ ^ 2 := mul_pos (half_pos hβ) (pow_pos hρ 2)
  linarith

lemma key (α β : ℝ) (hβ : 0 < β) (hα : α < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ σ, glFree α β ρ ≤ glFree α β σ) ∧ glFree α β ρ < 0 := by
  have hρ : 0 < -α / β := div_pos (neg_pos.mpr hα) hβ
  have hβ' : β ≠ 0 := hβ.ne'
  have hb : β * (-α / β) = -α := by field_simp
  exact ⟨-α / β, hρ, fun σ => min_lemma α β _ σ hβ hb, neg_lemma α β _ hβ hb hρ⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  obtain ⟨ρe, hρe, hmine, hnege⟩ :=
    key _ _ (w.βe_pos P T) (neg_of_cond _ _ (w.βe_pos P T) he)
  obtain ⟨ρp, hρp, hminp, hnegp⟩ :=
    key _ _ (w.βp_pos P T) (neg_of_cond _ _ (w.βp_pos P T) hp)
  refine ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, fun σ _ => ⟨?_, ?_⟩⟩
  · unfold twoFluidFree
    have h1 := hmine σ
    have h0 : glFree (w.αp P T) (w.βp P T) 0 = 0 := by unfold glFree; ring
    linarith
  · unfold twoFluidFree
    have h1 := hminp σ
    have h0 : glFree (w.αe P T) (w.βe P T) 0 = 0 := by unfold glFree; ring
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, h⟩
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · intro hc
    have h1 := (h ρp hρp.le).2
    have h2 := hc ρe hρe.le
    unfold twoFluidFree at h1
    linarith
  · intro hc
    have h1 := (h ρe hρe.le).1
    have h2 := hc ρp hρp.le
    unfold twoFluidFree at h1
    linarith
