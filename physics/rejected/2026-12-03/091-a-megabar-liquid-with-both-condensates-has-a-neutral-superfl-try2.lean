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
/-- London phase-gradient energy density of the two condensates (ħ = e = 1):
    electrons (charge −1) with phase gradient `ue`, protons (charge +1) with
    phase gradient `up`, both coupled to the shared vector potential `a`. -/
def londonEnergy (w : World) (ρe ρp ue up a : ℝ) : ℝ :=
  ρe / w.me * (ue + a) ^ 2 + ρp / w.mp * (up - a) ^ 2

/-- `ρ` is an equilibrium (global GL minimiser on `ρ ≥ 0`) density. -/
def IsGLMin (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      IsGLMin (w.αe P T) (w.βe P T) ρe ∧ IsGLMin (w.αp P T) (w.βp P T) ρp ∧
      ∃ K : ℝ, 0 < K ∧ K < ρe / w.me ∧ K < ρp / w.mp ∧
        ∀ ue up a : ℝ, K * (ue + up) ^ 2 ≤ londonEnergy w ρe ρp ue up a

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  simp only [glFree]
  have h1 : 0 ≤ β / 2 * σ ^ 2 := by
    have : 0 ≤ σ ^ 2 := sq_nonneg σ
    have : 0 ≤ β / 2 := by linarith
    exact mul_nonneg this (sq_nonneg σ)
  nlinarith [mul_nonneg hα hσ]

lemma gl_min_at {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : IsGLMin α β (-α / β) := by
  set r := -α / β with hr
  have hα' : α = -(β * r) := by
    rw [hr]
    first
      | (field_simp; done)
      | (field_simp; ring)
  refine ⟨?_, ?_⟩
  · rw [hr]
    exact div_nonneg (by linarith) hβ.le
  · intro σ hσ
    simp only [glFree]
    rw [hα']
    nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - r))]

lemma stiff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x y : ℝ) :
    c * d / (c + d) * (x + y) ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hc hd)]
  nlinarith [sq_nonneg (c * x - d * y)]

lemma K_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < c * d / (c + d) :=
  div_pos (mul_pos hc hd) (add_pos hc hd)

lemma K_lt_c {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : c * d / (c + d) < c := by
  rw [div_lt_iff₀ (add_pos hc hd)]
  nlinarith [mul_pos hc hc]

lemma K_lt_d {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : c * d / (c + d) < d := by
  rw [div_lt_iff₀ (add_pos hc hd)]
  nlinarith [mul_pos hd hd]

lemma london_bound (w : World) {ρe ρp : ℝ} (hc : 0 < ρe / w.me) (hd : 0 < ρp / w.mp)
    (ue up a : ℝ) :
    ρe / w.me * (ρp / w.mp) / (ρe / w.me + ρp / w.mp) * (ue + up) ^ 2
      ≤ londonEnergy w ρe ρp ue up a := by
  unfold londonEnergy
  have h := stiff hc hd (ue + a) (up - a)
  have e : ue + a + (up - a) = ue + up := by ring
  rw [e] at h
  exact h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hαe := alpha_neg (w.βe_pos P T) he
  have hαp := alpha_neg (w.βp_pos P T) hp
  have hρe : 0 < -w.αe P T / w.βe P T := div_pos (by linarith) (w.βe_pos P T)
  have hρp : 0 < -w.αp P T / w.βp P T := div_pos (by linarith) (w.βp_pos P T)
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hc : 0 < (-w.αe P T / w.βe P T) / w.me := div_pos hρe w.me_pos
  have hd : 0 < (-w.αp P T / w.βp P T) / w.mp := div_pos hρp hmp
  exact ⟨P, T, hP, hT, hL, hM, -w.αe P T / w.βe P T, -w.αp P T / w.βp P T, hρe, hρp,
    gl_min_at (w.βe_pos P T) hαe, gl_min_at (w.βp_pos P T) hαp,
    _, K_pos hc hd, K_lt_c hc hd, K_lt_d hc hd,
    fun ue up a => london_bound w hc hd ue up a⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h
