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
/-- London stiffness of the neutral (superfluid) mode of a two-component condensate
    with densities `ρe`, `ρp` and masses `me`, `mp`. -/
def neutralStiffness (me mp ρe ρp : ℝ) : ℝ :=
  (ρe / me) * (ρp / mp) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αe P T) (w.βe P T) ρe ≤ glFree (w.αe P T) (w.βe P T) σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αp P T) (w.βp P T) ρp ≤ glFree (w.αp P T) (w.βp P T) σ) ∧
      0 < neutralStiffness w.me w.mp ρe ρp ∧
      neutralStiffness w.me w.mp ρe ρp < ρe / w.me ∧
      neutralStiffness w.me w.mp ρe ρp < ρp / w.mp

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := by positivity
  unfold glFree
  nlinarith

lemma min_of {α β ρ : ℝ} (hβ : 0 < β) (hα : α = -(β * ρ)) :
    ∀ σ : ℝ, glFree α β ρ ≤ glFree α β σ := by
  intro σ
  subst hα
  unfold glFree
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

lemma minimizer {α β : ℝ} (hβ : 0 < β) (hα : α < 0) :
    0 < -α / β ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β (-α / β) ≤ glFree α β σ := by
  refine ⟨div_pos (neg_pos.mpr hα) hβ, fun σ _ => ?_⟩
  have hb : β ≠ 0 := hβ.ne'
  have key : α = -(β * (-α / β)) := by
    field_simp <;> ring_nf
  exact min_of hβ key σ

lemma stiff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b / (a + b) ∧ a * b / (a + b) < a ∧ a * b / (a + b) < b := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ha ha, mul_pos ha hb]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hb hb, mul_pos ha hb]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hαe := alpha_neg (w.βe_pos P T) he
  have hαp := alpha_neg (w.βp_pos P T) hp
  obtain ⟨hρe, hme⟩ := minimizer (w.βe_pos P T) hαe
  obtain ⟨hρp, hmp⟩ := minimizer (w.βp_pos P T) hαp
  refine ⟨P, T, hP, hT, hL, hM, _, _, hρe, hρp, hme, hmp, ?_⟩
  unfold neutralStiffness
  exact stiff (div_pos hρe w.me_pos) (div_pos hρp (lt_trans w.me_pos w.me_lt_mp))

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

lemma cond_of_min {α β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hmin : ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ) : GLCondensed α β := by
  intro h
  have h1 := hmin 0 le_rfl
  have h2 := h (ρ / 2) (by positivity)
  unfold glFree at h1 h2
  nlinarith [mul_pos hβ (mul_pos hρ hρ)]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, hme, hmp, _⟩
  exact ⟨P, T, hP, hT, hL, hM, cond_of_min (w.βe_pos P T) hρe hme,
    cond_of_min (w.βp_pos P T) hρp hmp⟩
