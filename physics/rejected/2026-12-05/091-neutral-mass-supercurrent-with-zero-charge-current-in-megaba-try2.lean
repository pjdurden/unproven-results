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
/-- Equilibrium (free-energy minimising) pair density of a GL condensate. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Electric supercurrent density in units of e: proton pairs carry +2e,
    electron pairs carry -2e; `ne, np` are pair densities, `ve, vp` pair velocities. -/
def chargeFlux (ne np ve vp : ℝ) : ℝ := 2 * np * vp - 2 * ne * ve

/-- Mass supercurrent density: pairs have masses `2 me` and `2 mp`. -/
def massFlux (me mp ne np ve vp : ℝ) : ℝ := 2 * me * ne * ve + 2 * mp * np * vp

/-- At megabar pressure and positive temperature, liquid metallic hydrogen can
    carry any prescribed mass supercurrent with exactly zero electric current. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∀ G : ℝ, ∃ ve vp : ℝ,
      chargeFlux (eqDensity (w.αe P T) (w.βe P T)) (eqDensity (w.αp P T) (w.βp P T)) ve vp = 0 ∧
      massFlux w.me w.mp (eqDensity (w.αe P T) (w.βe P T))
        (eqDensity (w.αp P T) (w.βp P T)) ve vp = G

-- @@ Proof
lemma condensed_density_pos {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) :
    0 < eqDensity α β := by
  have ha : α < 0 := by
    by_contra ha
    push_neg at ha
    apply h
    intro σ hσ
    have h1 : 0 ≤ α * σ := mul_nonneg ha hσ
    have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (by linarith) (sq_nonneg σ)
    have h3 : glFree α β 0 = 0 := by simp [glFree]
    rw [h3]
    unfold glFree
    linarith
  unfold eqDensity
  exact lt_max_of_lt_right (div_pos (neg_pos.mpr ha) hβ)

lemma neutral_flow (ne np me mp G : ℝ) (hne : 0 < ne) (hnp : 0 < np)
    (hme : 0 < me) (hmp : 0 < mp) :
    ∃ ve vp : ℝ, chargeFlux ne np ve vp = 0 ∧ massFlux me mp ne np ve vp = G := by
  have hD : 0 < 2 * ne * np * (me + mp) :=
    mul_pos (mul_pos (mul_pos two_pos hne) hnp) (add_pos hme hmp)
  refine ⟨np * G / (2 * ne * np * (me + mp)), ne * G / (2 * ne * np * (me + mp)), ?_, ?_⟩
  · unfold chargeFlux
    ring
  · unfold massFlux
    have e : 2 * me * ne * (np * G / (2 * ne * np * (me + mp)))
        + 2 * mp * np * (ne * G / (2 * ne * np * (me + mp)))
        = G * ((2 * ne * np * (me + mp)) / (2 * ne * np * (me + mp))) := by ring
    rw [e, div_self hD.ne', mul_one]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  refine ⟨P, T, hP, hT, hL, hM, ?_⟩
  intro G
  have hne := condensed_density_pos (w.βe_pos P T) he
  have hnp := condensed_density_pos (w.βp_pos P T) hp
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  exact neutral_flow _ _ _ _ G hne hnp w.me_pos hmp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, _, _, h⟩
  obtain ⟨ve, vp, hc, hm⟩ := h 1
  have h1 : eqDensity (-1) 1 = 1 := by norm_num [eqDensity]
  have h0 : eqDensity 1 1 = 0 := by norm_num [eqDensity]
  dsimp only [chargeFlux, massFlux] at hc hm
  rw [h1, h0] at hc hm
  linarith
