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
/-- Total homogeneous GL free energy of the electron and proton condensates. -/
def totalGL (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → totalGL w P T ρe ρp ≤ totalGL w P T σe σp) ∧
      (∀ σ : ℝ, 0 ≤ σ →
        totalGL w P T ρe ρp < totalGL w P T 0 σ ∧
        totalGL w P T ρe ρp < totalGL w P T σ 0)

-- @@ Proof
lemma glFree_zero (α β : ℝ) : glFree α β 0 = 0 := by
  simp [glFree]

lemma condensed_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  rw [glFree_zero]
  unfold glFree
  have h1 := mul_nonneg hα hσ
  have h2 := mul_nonneg hβ.le (sq_nonneg σ)
  nlinarith

lemma mul_ratio {α β : ℝ} (hβ : 0 < β) : β * (-α / β) = -α := by
  have hb : β ≠ 0 := hβ.ne'
  first
  | field_simp
  | (field_simp; ring)

lemma gl_min {α β ρ : ℝ} (hβ : 0 < β) (hρ : β * ρ = -α) (σ : ℝ) :
    glFree α β ρ ≤ glFree α β σ := by
  unfold glFree
  have h1 : β * ρ * σ = -α * σ := by rw [hρ]
  have h2 : β * ρ * ρ = -α * ρ := by rw [hρ]
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

lemma gl_neg {α β ρ : ℝ} (hβ : 0 < β) (hρ : β * ρ = -α) (hpos : 0 < ρ) :
    glFree α β ρ < 0 := by
  unfold glFree
  have h2 : β * ρ * ρ = -α * ρ := by rw [hρ]
  nlinarith [mul_pos hβ (mul_pos hpos hpos)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  have hαe := condensed_neg hβe he
  have hαp := condensed_neg hβp hp
  have hρe : w.βe P T * (-(w.αe P T) / w.βe P T) = -(w.αe P T) := mul_ratio hβe
  have hρp : w.βp P T * (-(w.αp P T) / w.βp P T) = -(w.αp P T) := mul_ratio hβp
  have pe : 0 < -(w.αe P T) / w.βe P T := div_pos (by linarith) hβe
  have pp : 0 < -(w.αp P T) / w.βp P T := div_pos (by linarith) hβp
  refine ⟨P, T, hP, hT, hL, hM, -(w.αe P T) / w.βe P T, -(w.αp P T) / w.βp P T,
    pe, pp, ?_, ?_⟩
  · intro σe σp _ _
    unfold totalGL
    have a := gl_min hβe hρe σe
    have b := gl_min hβp hρp σp
    linarith
  · intro σ _
    unfold totalGL
    have a := gl_min hβe hρe σ
    have b := gl_min hβp hρp σ
    have c := gl_neg hβe hρe pe
    have d := gl_neg hβp hρp pp
    simp only [glFree_zero]
    constructor <;> linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, _, hstrict⟩
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · intro h
    have s := (hstrict ρp hρp.le).1
    have m := h ρe hρe.le
    unfold totalGL at s
    linarith
  · intro h
    have s := (hstrict ρe hρe.le).2
    have m := h ρp hρp.le
    unfold totalGL at s
    linarith
