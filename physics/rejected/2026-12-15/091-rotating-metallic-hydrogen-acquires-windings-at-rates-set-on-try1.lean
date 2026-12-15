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
/-- `ρ` is an equilibrium density: it minimises the GL free energy on `ρ ≥ 0`. -/
def IsEqDensity (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Kinetic energy, in the frame rotating at angular velocity `Ω`, of a ring of unit
    radius (with hbar = 1). Electron pairs (mass `2 me`, charge -2e, density `ρe`) wind
    `Ne` times, proton pairs (mass `2 mp`, charge +2e, density `ρp`) wind `Np` times,
    and `φ` is the enclosed magnetic flux in units of h/2e. -/
def ringEnergy (w : World) (ρe ρp Ω : ℝ) (Ne Np : ℤ) (φ : ℝ) : ℝ :=
  ρe / (4 * w.me) * (((Ne : ℝ) - 2 * w.me * Ω) + φ) ^ 2 +
    ρp / (4 * w.mp) * (((Np : ℝ) - 2 * w.mp * Ω) - φ) ^ 2

/-- The windings `(Ne, Np)` are a ground state of the rotating ring: with a suitable
    flux, their energy is at most that of any other windings with any flux. -/
def RingGround (w : World) (ρe ρp Ω : ℝ) (Ne Np : ℤ) : Prop :=
  ∃ φ : ℝ, ∀ (M N : ℤ) (χ : ℝ),
    ringEnergy w ρe ρp Ω Ne Np φ ≤ ringEnergy w ρe ρp Ω M N χ

/-- Some megabar metallic liquid state has equilibrium densities for which the ground
    state windings of a rotating ring are exactly those whose sum is within 1/2 of
    `2 (me + mp) Ω`, whatever the densities are. -/
def Result (w : World) : Prop :=
  ∃ P T ρe ρp : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    IsEqDensity (w.αe P T) (w.βe P T) ρe ∧
    IsEqDensity (w.αp P T) (w.βp P T) ρp ∧
    ∀ (Ω : ℝ) (Ne Np : ℤ),
      RingGround w ρe ρp Ω Ne Np ↔
        |((Ne + Np : ℤ) : ℝ) - 2 * (w.me + w.mp) * Ω| ≤ 1 / 2

-- @@ Proof
theorem exists_eq {α β : ℝ} (hβ : 0 < β) : ∃ ρ, IsEqDensity α β ρ := by
  rcases le_total 0 α with hα | hα
  · refine ⟨0, le_refl _, fun σ hσ => ?_⟩
    unfold glFree
    have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
    have h2 : 0 ≤ β * σ ^ 2 := mul_nonneg hβ.le (sq_nonneg σ)
    nlinarith
  · obtain ⟨i, hi, hi0⟩ : ∃ i : ℝ, β * i = 1 ∧ 0 < i :=
      ⟨β⁻¹, mul_inv_cancel₀ hβ.ne', inv_pos.mpr hβ⟩
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ α = -(β * r) :=
      ⟨(-α) * i, mul_nonneg (by linarith) hi0.le, by linear_combination (-α) * hi⟩
    refine ⟨r, hr0, fun σ _ => ?_⟩
    unfold glFree
    rw [hr]
    nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - r))]

theorem condensed_iff {α β ρ : ℝ} (hβ : 0 < β) (h : IsEqDensity α β ρ) :
    GLCondensed α β ↔ 0 < ρ := by
  unfold GLCondensed
  constructor
  · intro hc
    rcases lt_or_eq_of_le h.1 with h0 | h0
    · exact h0
    · exfalso
      apply hc
      intro σ hσ
      have h1 := h.2 σ hσ
      rw [← h0] at h1
      exact h1
  · intro h0 hn
    have h1 := hn ρ h.1
    have h2 := h.2 (ρ / 2) (by linarith)
    have h4 : 0 < β * ρ ^ 2 := by positivity
    unfold glFree at h1 h2
    nlinarith

/-- Minimising over the flux leaves a positive multiple of the square of the sum. -/
theorem relax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧
      (∀ x y φ : ℝ, K * (x + y) ^ 2 ≤ a * (x + φ) ^ 2 + b * (y - φ) ^ 2) ∧
      (∀ x y : ℝ, ∃ φ : ℝ, a * (x + φ) ^ 2 + b * (y - φ) ^ 2 = K * (x + y) ^ 2) := by
  have hs : 0 < a + b := add_pos ha hb
  obtain ⟨i, hi, hi0⟩ : ∃ i : ℝ, (a + b) * i = 1 ∧ 0 < i :=
    ⟨(a + b)⁻¹, mul_inv_cancel₀ hs.ne', inv_pos.mpr hs⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ K * (a + b) = a * b :=
    ⟨a * b * i, mul_pos (mul_pos ha hb) hi0, by linear_combination (a * b) * hi⟩
  refine ⟨K, hK0, ?_, ?_⟩
  · intro x y φ
    have e : (a * (x + φ) ^ 2 + b * (y - φ) ^ 2) * (a + b) - K * (x + y) ^ 2 * (a + b)
        = (a * (x + φ) - b * (y - φ)) ^ 2 := by
      linear_combination (-(x + y) ^ 2) * hK
    have hsq := sq_nonneg (a * (x + φ) - b * (y - φ))
    rw [← e] at hsq
    exact le_of_mul_le_mul_right (sub_nonneg.mp hsq) hs
  · intro x y
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ * (a + b) = b * y - a * x :=
      ⟨(b * y - a * x) * i, by linear_combination (b * y - a * x) * hi⟩
    refine ⟨φ, ?_⟩
    apply mul_right_cancel₀ hs.ne'
    linear_combination (φ * (a + b) - (b * y - a * x)) * hφ - (x + y) ^ 2 * hK

/-- An integer is a nearest integer to `s` exactly when it is within 1/2 of `s`. -/
theorem nearest (n : ℤ) (s : ℝ) :
    (∀ m : ℤ, ((n : ℝ) - s) ^ 2 ≤ ((m : ℝ) - s) ^ 2) ↔ |(n : ℝ) - s| ≤ 1 / 2 := by
  constructor
  · intro h
    have h1 := h (n + 1)
    have h2 := h (n - 1)
    push_cast at h1 h2
    rw [abs_le]
    constructor <;> nlinarith
  · intro h m
    obtain ⟨h1, h2⟩ := abs_le.mp h
    rcases lt_trichotomy m n with hm | hm | hm
    · have hk : (m : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hm
      have k0 : 0 ≤ (n : ℝ) - m := by linarith
      have k1 : 0 ≤ (n : ℝ) - m - 1 := by linarith
      have k2 : 0 ≤ 1 / 2 - ((n : ℝ) - s) := by linarith
      nlinarith [mul_nonneg k0 k1, mul_nonneg k0 k2]
    · rw [hm]
    · have hk : (n : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hm
      have k0 : 0 ≤ (m : ℝ) - n := by linarith
      have k1 : 0 ≤ (m : ℝ) - n - 1 := by linarith
      have k2 : 0 ≤ 1 / 2 + ((n : ℝ) - s) := by linarith
      nlinarith [mul_nonneg k0 k1, mul_nonneg k0 k2]

/-- With both densities positive, the winding law holds. -/
theorem ring_law (w : World) {ρe ρp : ℝ} (he : 0 < ρe) (hp : 0 < ρp)
    (Ω : ℝ) (Ne Np : ℤ) :
    RingGround w ρe ρp Ω Ne Np ↔
      |((Ne + Np : ℤ) : ℝ) - 2 * (w.me + w.mp) * Ω| ≤ 1 / 2 := by
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 < ρe / (4 * w.me) := div_pos he (by linarith)
  have hb : 0 < ρp / (4 * w.mp) := div_pos hp (by linarith)
  obtain ⟨K, hK, hge, heq⟩ := relax ha hb
  refine Iff.trans ?_ (nearest (Ne + Np) (2 * (w.me + w.mp) * Ω))
  unfold RingGround
  constructor
  · rintro ⟨φ, h⟩ m
    obtain ⟨χ, hχ⟩ := heq ((m : ℝ) - 2 * w.me * Ω) (((0 : ℤ) : ℝ) - 2 * w.mp * Ω)
    have h1 := h m 0 χ
    have h2 := hge ((Ne : ℝ) - 2 * w.me * Ω) ((Np : ℝ) - 2 * w.mp * Ω) φ
    unfold ringEnergy at h1
    rw [hχ] at h1
    have h3 := le_trans h2 h1
    have h4 := le_of_mul_le_mul_left h3 hK
    push_cast at h4 ⊢
    nlinarith [h4]
  · intro h
    obtain ⟨φ, hφ⟩ := heq ((Ne : ℝ) - 2 * w.me * Ω) ((Np : ℝ) - 2 * w.mp * Ω)
    refine ⟨φ, fun M N χ => ?_⟩
    unfold ringEnergy
    rw [hφ]
    refine le_trans ?_ (hge ((M : ℝ) - 2 * w.me * Ω) ((N : ℝ) - 2 * w.mp * Ω) χ)
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have h5 := h (M + N)
    push_cast at h5
    nlinarith [h5]

/-- If one condensate is missing, a suitable flux cancels the effect of any rotation. -/
theorem no_threshold (w : World) {ρe ρp : ℝ} (he : 0 ≤ ρe) (hp : 0 ≤ ρp)
    (h : ρe = 0 ∨ ρp = 0) (Ω : ℝ) : RingGround w ρe ρp Ω 0 0 := by
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hn : ∀ (M N : ℤ) (χ : ℝ), 0 ≤ ringEnergy w ρe ρp Ω M N χ := by
    intro M N χ
    unfold ringEnergy
    have ha : 0 ≤ ρe / (4 * w.me) := div_nonneg he (by linarith)
    have hb : 0 ≤ ρp / (4 * w.mp) := div_nonneg hp (by linarith)
    exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  unfold RingGround
  rcases h with h | h
  · refine ⟨-(2 * w.mp * Ω), fun M N χ => ?_⟩
    have e : ringEnergy w ρe ρp Ω 0 0 (-(2 * w.mp * Ω)) = 0 := by
      unfold ringEnergy
      rw [h]
      push_cast
      ring
    rw [e]
    exact hn M N χ
  · refine ⟨2 * w.me * Ω, fun M N χ => ?_⟩
    have e : ringEnergy w ρe ρp Ω 0 0 (2 * w.me * Ω) = 0 := by
      unfold ringEnergy
      rw [h]
      push_cast
      ring
    rw [e]
    exact hn M N χ

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hl, hm, he, hp⟩
  obtain ⟨ρe, hρe⟩ := exists_eq (α := w.αe P T) (w.βe_pos P T)
  obtain ⟨ρp, hρp⟩ := exists_eq (α := w.αp P T) (w.βp_pos P T)
  have he0 : 0 < ρe := (condensed_iff (w.βe_pos P T) hρe).1 he
  have hp0 : 0 < ρp := (condensed_iff (w.βp_pos P T) hρp).1 hp
  unfold Result
  exact ⟨P, T, ρe, ρp, hP, hT, hl, hm, hρe, hρp,
    fun Ω Ne Np => ring_law w he0 hp0 Ω Ne Np⟩

/-- Converse: the winding law forces both species to be condensed. -/
theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, ρe, ρp, hP, hT, hl, hm, hρe, hρp, H⟩
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hs : (0 : ℝ) < 2 * (w.me + w.mp) := by linarith
  have no : ¬ (ρe = 0 ∨ ρp = 0) := by
    intro h0
    obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ, 2 * (w.me + w.mp) * Ω = 1 :=
      ⟨(2 * (w.me + w.mp))⁻¹, mul_inv_cancel₀ hs.ne'⟩
    have h := (H Ω 0 0).1 (no_threshold w hρe.1 hρp.1 h0 Ω)
    rw [hΩ] at h
    have h1 := (abs_le.mp h).1
    push_cast at h1
    linarith
  have he0 : 0 < ρe := lt_of_le_of_ne hρe.1 (fun h => no (Or.inl h.symm))
  have hp0 : 0 < ρp := lt_of_le_of_ne hρp.1 (fun h => no (Or.inr h.symm))
  unfold Hypothesis
  exact ⟨P, T, hP, hT, hl, hm, (condensed_iff (w.βe_pos P T) hρe).2 he0,
    (condensed_iff (w.βp_pos P T) hρp).2 hp0⟩

/-- A metallic liquid whose electrons are condensed and whose protons are normal. -/
def electronOnly : World :=
  { αe := fun _ _ => -1, βe := fun _ _ => 1,
    αp := fun _ _ => 1, βp := fun _ _ => 1,
    βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
    me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
    isLiquid := fun _ _ => True, isMetal := fun _ _ => True }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨electronOnly, fun hR => ?_⟩
  obtain ⟨P, T, _, _, _, _, _, hp⟩ := reverse _ hR
  unfold GLCondensed at hp
  apply hp
  intro σ hσ
  show glFree 1 1 0 ≤ glFree 1 1 σ
  unfold glFree
  nlinarith [sq_nonneg σ]
