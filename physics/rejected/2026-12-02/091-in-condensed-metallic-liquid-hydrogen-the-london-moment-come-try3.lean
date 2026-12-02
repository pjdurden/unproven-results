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
/-- Equilibrium GL density of one condensate: the minimiser of `glFree` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness `ρ/m` of the electron condensate at `(P, T)`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness `ρ/m` of the proton condensate at `(P, T)`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- Bulk London mismatch energy of a body rotating at angular velocity `ω`, as a function of
    `x = e B / (2 ω)` (the effective London mass). The electron condensate (charge −e) is
    matched at `x = me`, the proton condensate (charge +e) at `x = -mp`. -/
def rotE (ke kp me mp x : ℝ) : ℝ := ke * (x - me) ^ 2 + kp * (x + mp) ^ 2

/-- At some megabar, positive-temperature state, the rotating body has a unique
    energy-minimising London field `B = 2 m* ω / e`, and its effective mass `m*` lies strictly
    between `-mp` and `me`: it is never the bare electron mass. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ x : ℝ, -w.mp < x ∧ x < w.me ∧ ∀ y : ℝ, y ≠ x →
      rotE (stiffE w P T) (stiffP w P T) w.me w.mp x <
        rotE (stiffE w P T) (stiffP w P T) w.me w.mp y

-- @@ Proof
lemma condensed_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  simp only [glFree]
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (div_nonneg hβ.le (by norm_num)) (sq_nonneg σ)
  nlinarith

lemma eqDensity_pos {α β : ℝ} (hα : α < 0) (hβ : 0 < β) : 0 < eqDensity α β := by
  unfold eqDensity
  exact lt_max_iff.mpr (Or.inr (div_pos (neg_pos.mpr hα) hβ))

lemma key (ke kp m1 m2 : ℝ) (hke : 0 < ke) (hkp : 0 < kp) (hm : 0 < m1 + m2) :
    ∃ x : ℝ, -m2 < x ∧ x < m1 ∧ ∀ y : ℝ, y ≠ x →
      rotE ke kp m1 m2 x < rotE ke kp m1 m2 y := by
  have hs : 0 < ke + kp := by linarith
  have hs' : ke + kp ≠ 0 := hs.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x * (ke + kp) = ke * m1 - kp * m2 :=
    ⟨(ke * m1 - kp * m2) / (ke + kp), (eq_div_iff hs').mp rfl⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have h2 : x * (ke + kp) ≤ -m2 * (ke + kp) := mul_le_mul_of_nonneg_right h hs.le
    nlinarith [mul_pos hke hm]
  · by_contra h
    push_neg at h
    have h2 : m1 * (ke + kp) ≤ x * (ke + kp) := mul_le_mul_of_nonneg_right h hs.le
    nlinarith [mul_pos hkp hm]
  · intro y hy
    have hid : rotE ke kp m1 m2 y - rotE ke kp m1 m2 x = (ke + kp) * (y - x) ^ 2 := by
      unfold rotE
      linear_combination (2 * (y - x)) * hx
    have hsq : 0 < (y - x) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hy)))
    have hpos : 0 < (ke + kp) * (y - x) ^ 2 := mul_pos hs hsq
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, _, _, he, hp⟩
  have hαe := condensed_neg (w.βe_pos P T) he
  have hαp := condensed_neg (w.βp_pos P T) hp
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hke : 0 < stiffE w P T := div_pos (eqDensity_pos hαe (w.βe_pos P T)) w.me_pos
  have hkp : 0 < stiffP w P T := div_pos (eqDensity_pos hαp (w.βp_pos P T)) hmp
  have hm : 0 < w.me + w.mp := by linarith [w.me_pos]
  exact ⟨P, T, hP, hT, key _ _ _ _ hke hkp hm⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, x, _, hx2, hmin⟩
  have h := hmin _ (ne_of_lt hx2).symm
  simp only [rotE, stiffE, stiffP, eqDensity] at h
  norm_num at h <;> nlinarith [sq_nonneg (x - 1)]
