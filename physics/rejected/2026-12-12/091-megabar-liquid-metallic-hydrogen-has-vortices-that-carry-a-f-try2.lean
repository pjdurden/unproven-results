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

/-- Flux (in units of the flux quantum) carried by a vortex winding only the electron
    phase in the two-component London limit: `(ρe/me) / (ρe/me + ρp/mp)`. -/
def electronVortexFlux (ρe me ρp mp : ℝ) : ℝ :=
  (ρe / me) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∃ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe ∧
                  IsGLEquilibrium (w.αp P T) (w.βp P T) ρp) ∧
    ∀ ρe ρp : ℝ, IsGLEquilibrium (w.αe P T) (w.βe P T) ρe →
                 IsGLEquilibrium (w.αp P T) (w.βp P T) ρp →
      0 < electronVortexFlux ρe w.me ρp w.mp ∧ electronVortexFlux ρe w.me ρp w.mp < 1

-- @@ Proof
lemma glEq_exists {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) :
    ∃ ρ, IsGLEquilibrium α β ρ := by
  have hβ0 : β ≠ 0 := hβ.ne'
  obtain ⟨r, rfl⟩ : ∃ r, α = β * r := ⟨α / β, by field_simp⟩
  unfold GLCondensed at h
  have hneg : r < 0 := by
    by_contra hc
    push_neg at hc
    apply h
    intro σ hσ
    unfold glFree
    nlinarith [mul_nonneg (mul_nonneg hβ.le hc) hσ, mul_nonneg hβ.le (sq_nonneg σ)]
  refine ⟨-r, by linarith, fun σ _ => ?_⟩
  unfold glFree
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ + r))]

lemma pos_of_eq {α β ρ : ℝ} (h : GLCondensed α β) (hm : IsGLEquilibrium α β ρ) :
    0 < ρ := by
  unfold GLCondensed at h
  rcases hm with ⟨h0, hmin⟩
  rcases h0.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply h
    intro σ hσ
    have := hmin σ hσ
    rw [← heq] at this
    exact this

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  obtain ⟨ρe, hρe⟩ := glEq_exists (w.βe_pos P T) he
  obtain ⟨ρp, hρp⟩ := glEq_exists (w.βp_pos P T) hp
  refine ⟨P, T, hP, hT, hL, hM, ⟨ρe, ρp, hρe, hρp⟩, fun σe σp hse hsp => ?_⟩
  have h1 := pos_of_eq he hse
  have h2 := pos_of_eq hp hsp
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have a : 0 < σe / w.me := div_pos h1 hme
  have b : 0 < σp / w.mp := div_pos h2 hmp
  unfold electronVortexFlux
  exact ⟨div_pos a (add_pos a b), (div_lt_one (add_pos a b)).2 (lt_add_of_pos_right _ b)⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, _, _, _, hall⟩
  have h1 : IsGLEquilibrium (-1) 1 1 :=
    ⟨by norm_num, fun σ _ => by unfold glFree; nlinarith [sq_nonneg (σ - 1)]⟩
  have h2 : IsGLEquilibrium 1 1 0 :=
    ⟨le_refl _, fun σ hσ => by unfold glFree; nlinarith [sq_nonneg σ]⟩
  have := (hall 1 0 h1 h2).2
  norm_num [electronVortexFlux] at this
