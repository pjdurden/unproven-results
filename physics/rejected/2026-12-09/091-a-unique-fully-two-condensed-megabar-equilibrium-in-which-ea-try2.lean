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
def twoFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- Share of a London weight `a` in the total `a + b`. -/
def fluxFraction (a b : ℝ) : ℝ := a / (a + b)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → (σe ≠ ρe ∨ σp ≠ ρp) →
        twoFree w P T ρe ρp < twoFree w P T σe σp) ∧
      0 < fluxFraction (ρe / w.me) (ρp / w.mp) ∧
      fluxFraction (ρe / w.me) (ρp / w.mp) < 1 ∧
      0 < fluxFraction (ρp / w.mp) (ρe / w.me) ∧
      fluxFraction (ρp / w.mp) (ρe / w.me) < 1

-- @@ Proof
lemma glFree_zero (α β : ℝ) : glFree α β 0 = 0 := by simp [glFree]

lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  rw [glFree_zero]
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 :=
    mul_nonneg (div_nonneg hβ.le (by norm_num)) (sq_nonneg σ)
  linarith

lemma gl_sq {α β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    glFree α β σ - glFree α β (-α / β) = β / 2 * (σ - (-α / β)) ^ 2 := by
  have hb : β ≠ 0 := hβ.ne'
  have e : α / β * β = α := div_mul_cancel₀ α hb
  unfold glFree
  linear_combination (-(σ + α / β)) * e

lemma frac_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < fluxFraction a b ∧ fluxFraction a b < 1 := by
  unfold fluxFraction
  exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, -, -, he, hp⟩
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  have hαe := alpha_neg hβe he
  have hαp := alpha_neg hβp hp
  have hρe : 0 < -w.αe P T / w.βe P T := div_pos (by linarith) hβe
  have hρp : 0 < -w.αp P T / w.βp P T := div_pos (by linarith) hβp
  have hmp : 0 < w.mp := by linarith [w.me_pos, w.me_lt_mp]
  have ha : 0 < (-w.αe P T / w.βe P T) / w.me := div_pos hρe w.me_pos
  have hb : 0 < (-w.αp P T / w.βp P T) / w.mp := div_pos hρp hmp
  obtain ⟨f1, f2⟩ := frac_bounds ha hb
  obtain ⟨g1, g2⟩ := frac_bounds hb ha
  refine ⟨P, T, hP, hT, -w.αe P T / w.βe P T, -w.αp P T / w.βp P T,
    hρe, hρp, ?_, f1, f2, g1, g2⟩
  intro σe σp _ _ hne
  have de := gl_sq (α := w.αe P T) hβe σe
  have dp := gl_sq (α := w.αp P T) hβp σp
  have qe : 0 ≤ w.βe P T / 2 * (σe - (-w.αe P T / w.βe P T)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have qp : 0 ≤ w.βp P T / 2 * (σp - (-w.αp P T / w.βp P T)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold twoFree
  rcases hne with h | h
  · have s : 0 < (σe - (-w.αe P T / w.βe P T)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))
    have : 0 < w.βe P T / 2 * (σe - (-w.αe P T / w.βe P T)) ^ 2 :=
      mul_pos (by linarith) s
    linarith
  · have s : 0 < (σp - (-w.αp P T / w.βp P T)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))
    have : 0 < w.βp P T / 2 * (σp - (-w.αp P T / w.βp P T)) ^ 2 :=
      mul_pos (by linarith) s
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => 1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, ρe, ρp, hρe, hρp, hmin, _⟩
  have := hmin 0 ρp le_rfl hρp.le (Or.inl (ne_of_lt hρe))
  norm_num [twoFree, glFree] at this <;> nlinarith [sq_nonneg ρe]
