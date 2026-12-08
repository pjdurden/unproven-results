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
/-- Total homogeneous GL free-energy density of the electron–proton liquid at state
    `(P, T)` with electron and proton superfluid densities `ρe`, `ρp`. -/
def totalFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- At some megabar, positive-temperature liquid metallic state, the two-species free
    energy has a unique global minimiser on the physical quadrant, with both
    condensate densities strictly positive, and every state with at least one species
    normal lies a finite gap `Δ > 0` above it. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → ¬ (σe = ρe ∧ σp = ρp) →
          totalFree w P T ρe ρp < totalFree w P T σe σp) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → (σe = 0 ∨ σp = 0) →
          totalFree w P T ρe ρp + Δ ≤ totalFree w P T σe σp

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg σ)
  have h0 : α * 0 + β / 2 * (0:ℝ) ^ 2 = 0 := by ring
  linarith

lemma cond_param {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) :
    ∃ ρ : ℝ, 0 < ρ ∧ α = -(β * ρ) := by
  have hα := alpha_neg hβ h
  have hb : β ≠ 0 := hβ.ne'
  refine ⟨-α / β, div_pos (by linarith) hβ, ?_⟩
  have e : β * (-α / β) = -α := by field_simp
  linarith

lemma glFree_sq (β ρ σ : ℝ) :
    glFree (-(β * ρ)) β σ = glFree (-(β * ρ)) β ρ + β / 2 * (σ - ρ) ^ 2 := by
  unfold glFree
  ring

lemma sq_term_nonneg (b x y : ℝ) (hb : 0 < b) : 0 ≤ b / 2 * (x - y) ^ 2 :=
  mul_nonneg (div_nonneg hb.le zero_le_two) (sq_nonneg _)

lemma sq_term_pos (b x y : ℝ) (hb : 0 < b) (h : x ≠ y) : 0 < b / 2 * (x - y) ^ 2 :=
  mul_pos (div_pos hb two_pos)
    (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h))))

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  obtain ⟨ρe, hρe, hae⟩ := cond_param (w.βe_pos P T) he
  obtain ⟨ρp, hρp, hap⟩ := cond_param (w.βp_pos P T) hp
  have key : ∀ σe σp : ℝ, totalFree w P T σe σp =
      totalFree w P T ρe ρp + w.βe P T / 2 * (σe - ρe) ^ 2
        + w.βp P T / 2 * (σp - ρp) ^ 2 := by
    intro σe σp
    unfold totalFree
    rw [hae, hap, glFree_sq (w.βe P T) ρe σe, glFree_sq (w.βp P T) ρp σp]
    ring
  refine ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, ?_, ?_⟩
  · intro σe σp _ _ hne
    have k := key σe σp
    by_cases h1 : σe = ρe
    · have h2 : σp ≠ ρp := fun h2 => hne ⟨h1, h2⟩
      have a1 := sq_term_nonneg (w.βe P T) σe ρe (w.βe_pos P T)
      have a2 := sq_term_pos (w.βp P T) σp ρp (w.βp_pos P T) h2
      linarith
    · have a1 := sq_term_pos (w.βe P T) σe ρe (w.βe_pos P T) h1
      have a2 := sq_term_nonneg (w.βp P T) σp ρp (w.βp_pos P T)
      linarith
  · refine ⟨min (w.βe P T / 2 * ρe ^ 2) (w.βp P T / 2 * ρp ^ 2), lt_min ?_ ?_, ?_⟩
    · exact mul_pos (div_pos (w.βe_pos P T) two_pos) (pow_pos hρe 2)
    · exact mul_pos (div_pos (w.βp_pos P T) two_pos) (pow_pos hρp 2)
    · intro σe σp _ _ h
      have k := key σe σp
      rcases h with h | h
      · subst h
        have m := min_le_left (w.βe P T / 2 * ρe ^ 2) (w.βp P T / 2 * ρp ^ 2)
        have a2 := sq_term_nonneg (w.βp P T) σp ρp (w.βp_pos P T)
        have e : w.βe P T / 2 * (0 - ρe) ^ 2 = w.βe P T / 2 * ρe ^ 2 := by ring
        linarith
      · subst h
        have m := min_le_right (w.βe P T / 2 * ρe ^ 2) (w.βp P T / 2 * ρp ^ 2)
        have a1 := sq_term_nonneg (w.βe P T) σe ρe (w.βe_pos P T)
        have e : w.βp P T / 2 * (0 - ρp) ^ 2 = w.βp P T / 2 * ρp ^ 2 := by ring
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
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, hmin, -⟩
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · intro h
    have h1 := hmin 0 ρp le_rfl hρp.le (fun hh => hρe.ne' hh.1.symm)
    have h2 := h ρe hρe.le
    unfold totalFree at h1
    linarith
  · intro h
    have h1 := hmin ρe 0 hρe.le le_rfl (fun hh => hρp.ne' hh.2.symm)
    have h2 := h ρp hρp.le
    unfold totalFree at h1
    linarith
