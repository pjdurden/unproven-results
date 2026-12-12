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
/-- `ρ` is an equilibrium condensate density: a global minimiser of the GL energy on `ρ ≥ 0`. -/
def IsGLEquilibrium (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- London kinetic energy density (units ħ = e = 1) of uniform phase gradients `ge`
    (electrons, charge −e) and `gp` (protons, charge +e) in a uniform vector potential `A`. -/
def londonEnergy (ρe me ρp mp ge gp A : ℝ) : ℝ :=
  ρe / me / 2 * (ge + A) ^ 2 + ρp / mp / 2 * (gp - A) ^ 2

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∃ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe ∧
                  IsGLEquilibrium (w.αp P T) (w.βp P T) ρp) ∧
    ∀ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe →
                 IsGLEquilibrium (w.αp P T) (w.βp P T) ρp →
      ∃ κ : ℝ, 0 < κ ∧
        (∀ ge gp A : ℝ, κ * (ge + gp) ^ 2 ≤ londonEnergy ρe w.me ρp w.mp ge gp A) ∧
        (∀ ge gp : ℝ, ∃ A : ℝ, londonEnergy ρe w.me ρp w.mp ge gp A = κ * (ge + gp) ^ 2)

-- @@ Proof
lemma alpha_neg_of_condensed {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  have h0 : glFree α β 0 = 0 := by simp [glFree]
  rw [h0]
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (div_nonneg hβ.le (by norm_num)) (sq_nonneg _)
  linarith

lemma gl_eq_exists {α β : ℝ} (hβ : 0 < β) (hα : α < 0) :
    IsGLEquilibrium α β (-α / β) := by
  have hb : β ≠ 0 := hβ.ne'
  refine ⟨div_nonneg (by linarith) hβ.le, fun σ _ => ?_⟩
  have key : glFree α β σ - glFree α β (-α / β) = β / 2 * (σ + α / β) ^ 2 := by
    unfold glFree
    field_simp
    ring
  have : 0 ≤ β / 2 * (σ + α / β) ^ 2 :=
    mul_nonneg (div_nonneg hβ.le (by norm_num)) (sq_nonneg _)
  linarith

lemma eq_pos {α β ρ : ℝ} (hc : GLCondensed α β) (he : IsGLEquilibrium α β ρ) : 0 < ρ := by
  rcases he with ⟨h0, hmin⟩
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hc
    intro σ hσ
    rw [h]
    exact hmin σ hσ

lemma london_identity (a b ge gp A : ℝ) (hab : a + b ≠ 0) :
    a / 2 * (ge + A) ^ 2 + b / 2 * (gp - A) ^ 2 =
      a * b / (2 * (a + b)) * (ge + gp) ^ 2
        + (a + b) / 2 * (A - (b * gp - a * ge) / (a + b)) ^ 2 := by
  field_simp
  ring

lemma stiffness (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ ge gp A : ℝ, κ * (ge + gp) ^ 2 ≤ a / 2 * (ge + A) ^ 2 + b / 2 * (gp - A) ^ 2) ∧
      (∀ ge gp : ℝ, ∃ A : ℝ, a / 2 * (ge + A) ^ 2 + b / 2 * (gp - A) ^ 2 = κ * (ge + gp) ^ 2) := by
  have hab : a + b ≠ 0 := by linarith
  refine ⟨a * b / (2 * (a + b)), div_pos (mul_pos ha hb) (by linarith),
    fun ge gp A => ?_, fun ge gp => ⟨(b * gp - a * ge) / (a + b), ?_⟩⟩
  · rw [london_identity a b ge gp A hab]
    have : 0 ≤ (a + b) / 2 * (A - (b * gp - a * ge) / (a + b)) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by norm_num)) (sq_nonneg _)
    linarith
  · rw [london_identity a b ge gp _ hab]
    simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hce, hcp⟩
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  refine ⟨P, T, hP, hT, hL, hM,
    ⟨_, _, gl_eq_exists hβe (alpha_neg_of_condensed hβe hce),
           gl_eq_exists hβp (alpha_neg_of_condensed hβp hcp)⟩, ?_⟩
  intro ρe ρp he hp
  have ha : 0 < ρe / w.me := div_pos (eq_pos hce he) w.me_pos
  have hb : 0 < ρp / w.mp := div_pos (eq_pos hcp hp) (w.me_pos.trans w.me_lt_mp)
  unfold londonEnergy
  exact stiffness _ _ ha hb

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => 1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, _, _, _, hall⟩
  have he : IsGLEquilibrium 1 1 0 := by
    refine ⟨le_refl _, fun σ hσ => ?_⟩
    unfold glFree
    nlinarith [sq_nonneg σ]
  have hp : IsGLEquilibrium (-1) 1 1 := by
    refine ⟨zero_le_one, fun σ _ => ?_⟩
    unfold glFree
    nlinarith [sq_nonneg (σ - 1)]
  obtain ⟨κ, hκ, hle, _⟩ := hall 0 1 he hp
  have := hle 1 0 0
  unfold londonEnergy at this
  norm_num at this
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ⟨ρe, ρp, he, hp⟩, hall⟩
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · intro h
    obtain ⟨κ, hκ, hle, _⟩ := hall 0 ρp ⟨le_refl _, h⟩ hp
    have := hle 1 0 0
    unfold londonEnergy at this
    norm_num at this
    linarith
  · intro h
    obtain ⟨κ, hκ, hle, _⟩ := hall ρe 0 he ⟨le_refl _, h⟩
    have := hle 0 1 0
    unfold londonEnergy at this
    norm_num at this
    linarith
