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
/-- The joint homogeneous free energy of the two condensates has a unique global
    minimiser on the admissible quadrant, and both of its densities are strictly positive. -/
def UniqueTwoCondensateEquilibrium (αe βe αp βp : ℝ) : Prop :=
  ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
    ∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → (σe, σp) ≠ (ρe, ρp) →
      glFree αe βe ρe + glFree αp βp ρp < glFree αe βe σe + glFree αp βp σp

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    UniqueTwoCondensateEquilibrium (w.αe P T) (w.βe P T) (w.αp P T) (w.βp P T)

-- @@ Proof
lemma gl_sq {α β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    glFree α β σ = glFree α β (-α / β) + β / 2 * (σ + α / β) ^ 2 := by
  have hβ' : β ≠ 0 := hβ.ne'
  unfold glFree
  field_simp
  ring

lemma gl_le {α β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    glFree α β (-α / β) ≤ glFree α β σ := by
  rw [gl_sq hβ σ]
  have := mul_nonneg (by linarith : (0:ℝ) ≤ β / 2) (sq_nonneg (σ + α / β))
  linarith

lemma gl_strict {α β : ℝ} (hβ : 0 < β) (σ : ℝ) (h : σ ≠ -α / β) :
    glFree α β (-α / β) < glFree α β σ := by
  rw [gl_sq hβ σ]
  have hnd : -α / β = -(α / β) := neg_div β α
  have hne : σ + α / β ≠ 0 := by
    intro h'
    apply h
    linarith
  have hsq : 0 < (σ + α / β) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hq : 0 < β / 2 * (σ + α / β) ^ 2 := mul_pos (by linarith) hsq
  linarith

lemma neg_of_condensed {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨P, T, hP, hT, hL, hM, he, hp⟩ := h
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  have hαe := neg_of_condensed hβe he
  have hαp := neg_of_condensed hβp hp
  refine ⟨P, T, hP, hT, hL, hM, -(w.αe P T) / w.βe P T, -(w.αp P T) / w.βp P T,
    div_pos (neg_pos.mpr hαe) hβe, div_pos (neg_pos.mpr hαp) hβp, ?_⟩
  intro σe σp _ _ hne
  by_cases h1 : σe = -(w.αe P T) / w.βe P T
  · have h2 : σp ≠ -(w.αp P T) / w.βp P T := by
      intro h2
      exact hne (by rw [h1, h2])
    have := gl_strict hβp σp h2
    have := gl_le (α := w.αe P T) hβe σe
    linarith
  · have := gl_strict hβe σe h1
    have := gl_le (α := w.αp P T) hβp σp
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
  intro w h
  obtain ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, hmin⟩ := h
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · intro hc
    have h0 := hc ρe hρe.le
    have hs := hmin 0 ρp le_rfl hρp.le (by
      intro heq
      simp only [Prod.mk.injEq] at heq
      linarith [heq.1])
    linarith
  · intro hc
    have h0 := hc ρp hρp.le
    have hs := hmin ρe 0 hρe.le le_rfl (by
      intro heq
      simp only [Prod.mk.injEq] at heq
      linarith [heq.2])
    linarith
