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
/-- Homogeneous GL equilibrium density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness of the electron condensate, `ρe / me`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness of the proton condensate, `ρp / mp`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- London kinetic energy of uniform phase gradients `ge`, `gp` in vector potential
    `a = eA`; electrons carry charge `-e`, protons `+e`. -/
def londonE (w : World) (P T ge gp a : ℝ) : ℝ :=
  stiffE w P T / 2 * (ge + a) ^ 2 + stiffP w P T / 2 * (gp - a) ^ 2

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ks : ℝ, 0 < ks ∧
      (∀ ge gp a : ℝ, ks / 2 * (ge + gp) ^ 2 ≤ londonE w P T ge gp a) ∧
      (∀ ge gp : ℝ, ∃ a : ℝ, londonE w P T ge gp a = ks / 2 * (ge + gp) ^ 2)

-- @@ Proof
lemma neg_of_condensed {α β : ℝ} (hc : GLCondensed α β) (hβ : 0 < β) : α < 0 := by
  by_contra h
  push_neg at h
  apply hc
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg h hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma condensed_of_neg {α β : ℝ} (hα : α < 0) (hβ : 0 < β) : GLCondensed α β := by
  intro h
  have hβ' : β ≠ 0 := hβ.ne'
  have hs : 0 < -α / β := div_pos (neg_pos.mpr hα) hβ
  have hbs : β * (-α / β) = -α := by field_simp <;> ring
  have key : β / 2 * (-α / β) ^ 2 = (β * (-α / β)) * (-α / β) / 2 := by ring
  rw [hbs] at key
  have h1 := h (-α / β) hs.le
  unfold glFree at h1
  nlinarith [mul_pos (neg_pos.mpr hα) hs]

lemma eqDensity_pos {α β : ℝ} (hα : α < 0) (hβ : 0 < β) : 0 < eqDensity α β := by
  unfold eqDensity
  exact lt_max_iff.mpr (Or.inr (div_pos (neg_pos.mpr hα) hβ))

lemma eqDensity_nonneg (α β : ℝ) : 0 ≤ eqDensity α β := by
  unfold eqDensity
  exact le_max_left _ _

lemma eqDensity_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) : eqDensity α β = 0 := by
  unfold eqDensity
  apply max_eq_left
  have : 0 ≤ α / β := div_nonneg hα hβ.le
  rw [neg_div]
  linarith

lemma london_ident (Ke Kp ge gp a : ℝ) (h : 0 < Ke + Kp) :
    Ke / 2 * (ge + a) ^ 2 + Kp / 2 * (gp - a) ^ 2 =
      Ke * Kp / (Ke + Kp) / 2 * (ge + gp) ^ 2 +
        (Ke + Kp) / 2 * (a - (Kp * gp - Ke * ge) / (Ke + Kp)) ^ 2 := by
  have hS : Ke + Kp ≠ 0 := h.ne'
  field_simp
  ring

lemma london_lower (Ke Kp ge gp a : ℝ) (h : 0 < Ke + Kp) :
    Ke * Kp / (Ke + Kp) / 2 * (ge + gp) ^ 2 ≤
      Ke / 2 * (ge + a) ^ 2 + Kp / 2 * (gp - a) ^ 2 := by
  rw [london_ident Ke Kp ge gp a h]
  have := mul_nonneg (half_pos h).le (sq_nonneg (a - (Kp * gp - Ke * ge) / (Ke + Kp)))
  linarith

lemma london_attain (Ke Kp ge gp : ℝ) (h : 0 < Ke + Kp) :
    Ke / 2 * (ge + (Kp * gp - Ke * ge) / (Ke + Kp)) ^ 2 +
        Kp / 2 * (gp - (Kp * gp - Ke * ge) / (Ke + Kp)) ^ 2 =
      Ke * Kp / (Ke + Kp) / 2 * (ge + gp) ^ 2 := by
  rw [london_ident Ke Kp ge gp _ h]
  simp

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hαe := neg_of_condensed he (w.βe_pos P T)
  have hαp := neg_of_condensed hp (w.βp_pos P T)
  have hKe : 0 < stiffE w P T := by
    unfold stiffE
    exact div_pos (eqDensity_pos hαe (w.βe_pos P T)) w.me_pos
  have hKp : 0 < stiffP w P T := by
    unfold stiffP
    exact div_pos (eqDensity_pos hαp (w.βp_pos P T)) (lt_trans w.me_pos w.me_lt_mp)
  have hS : 0 < stiffE w P T + stiffP w P T := add_pos hKe hKp
  refine ⟨P, T, hP, hT, hL, hM,
    stiffE w P T * stiffP w P T / (stiffE w P T + stiffP w P T),
    div_pos (mul_pos hKe hKp) hS, ?_, ?_⟩
  · intro ge gp a
    unfold londonE
    exact london_lower _ _ ge gp a hS
  · intro ge gp
    refine ⟨(stiffP w P T * gp - stiffE w P T * ge) / (stiffE w P T + stiffP w P T), ?_⟩
    unfold londonE
    exact london_attain _ _ ge gp hS

/-- A world whose protons never condense. -/
def noProton : World :=
  { αe := fun _ _ => -1, βe := fun _ _ => 1,
    αp := fun _ _ => 1, βp := fun _ _ => 1,
    βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
    me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
    isLiquid := fun _ _ => True, isMetal := fun _ _ => True }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨noProton, ?_⟩
  rintro ⟨P, T, _, _, _, _, ks, hks, hlow, _⟩
  have h0 : stiffP noProton P T = 0 := by
    show eqDensity 1 1 / 1836 = 0
    rw [eqDensity_zero (by norm_num) one_pos]
    simp
  have h := hlow 1 0 (-1)
  unfold londonE at h
  rw [h0] at h
  norm_num at h
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ks, hks, hlow, -⟩
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hKe0 : 0 ≤ stiffE w P T := by
    unfold stiffE
    exact div_nonneg (eqDensity_nonneg _ _) hme.le
  have hKp0 : 0 ≤ stiffP w P T := by
    unfold stiffP
    exact div_nonneg (eqDensity_nonneg _ _) hmp.le
  have hKe : 0 < stiffE w P T := by
    rcases hKe0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hlow 1 0 0
      unfold londonE at h1
      rw [← h] at h1
      norm_num at h1
      linarith
  have hKp : 0 < stiffP w P T := by
    rcases hKp0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hlow 0 1 0
      unfold londonE at h1
      rw [← h] at h1
      norm_num at h1
      linarith
  have hαe : w.αe P T < 0 := by
    by_contra hα
    push_neg at hα
    have hz := eqDensity_zero hα (w.βe_pos P T)
    unfold stiffE at hKe
    rw [hz, zero_div] at hKe
    exact lt_irrefl _ hKe
  have hαp : w.αp P T < 0 := by
    by_contra hα
    push_neg at hα
    have hz := eqDensity_zero hα (w.βp_pos P T)
    unfold stiffP at hKp
    rw [hz, zero_div] at hKp
    exact lt_irrefl _ hKp
  exact ⟨P, T, hP, hT, hL, hM, condensed_of_neg hαe (w.βe_pos P T),
    condensed_of_neg hαp (w.βp_pos P T)⟩
