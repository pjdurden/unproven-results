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
/-- Equilibrium condensate density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Kinetic (gradient) energy density of a uniform state in which the electron
    condensate (charge −1, stiffness `a = ρe/me`) and the proton condensate
    (charge +1, stiffness `b = ρp/mp`) both wind their phase with unit gradient,
    in the presence of a uniform vector potential `A` (units e = ħ = 1). -/
def windEnergy (a b A : ℝ) : ℝ := a * (1 + A) ^ 2 + b * (1 - A) ^ 2

/-- There is a megabar, positive-temperature metallic liquid state in which a
    co-directional phase winding of both condensates carries an energy that no
    vector potential can bring below a fixed positive constant: an unscreenable
    (neutral) superflow. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      c ≤ windEnergy (eqDensity (w.αe P T) (w.βe P T) / w.me)
                     (eqDensity (w.αp P T) (w.βp P T) / w.mp) A

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  simp only [glFree]
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma eqDensity_pos {α β : ℝ} (hα : α < 0) (hβ : 0 < β) : 0 < eqDensity α β :=
  lt_max_of_lt_right (div_pos (neg_pos.mpr hα) hβ)

lemma wind_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A : ℝ) :
    4 * a * b / (a + b) ≤ windEnergy a b A := by
  unfold windEnergy
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * (1 + A) - b * (1 - A))]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hρe := eqDensity_pos (alpha_neg (w.βe_pos P T) he) (w.βe_pos P T)
  have hρp := eqDensity_pos (alpha_neg (w.βp_pos P T) hp) (w.βp_pos P T)
  have ha : 0 < eqDensity (w.αe P T) (w.βe P T) / w.me := div_pos hρe w.me_pos
  have hb : 0 < eqDensity (w.αp P T) (w.βp P T) / w.mp :=
    div_pos hρp (lt_trans w.me_pos w.me_lt_mp)
  refine ⟨P, T, hP, hT, hL, hM, _, by positivity, fun A => wind_lower ha hb A⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, _, _, c, hc, h⟩
  have h1 : c ≤ windEnergy (eqDensity (-1) 1 / 1) (eqDensity 1 1 / 1836) (-1) := h (-1)
  have hz : eqDensity 1 1 = 0 := by
    unfold eqDensity
    rw [max_eq_left (by norm_num)]
  rw [hz] at h1
  unfold windEnergy at h1
  norm_num at h1 <;> linarith
