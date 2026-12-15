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
/-- Reduced Planck constant in SI units. -/
def hbar : ℝ := 6.62607015e-34 / (2 * Real.pi)

/-- Velocity, relative to a ring of radius `R` rotating at angular velocity `Ω`, of electron
    pairs (mass `2 me`, charge `-2e`) with winding number `n`, when the flux through the
    ring is `f` in units of `h / 2e`. -/
def slipE (w : World) (R Ω f : ℝ) (n : ℤ) : ℝ :=
  hbar * ((n : ℝ) + f) / (2 * w.me * R) - Ω * R

/-- The same for proton pairs (mass `2 mp`, charge `+2e`) with winding number `k`. -/
def slipP (w : World) (R Ω f : ℝ) (k : ℤ) : ℝ :=
  hbar * ((k : ℝ) - f) / (2 * w.mp * R) - Ω * R

/-- Energy density of the ring in the rotating frame: the GL free energy of each condensate
    plus its kinetic energy `(1/2) (2 m) ρ s^2` relative to the ring. -/
def ringEnergy (w : World) (P T R Ω f : ℝ) (n k : ℤ) (ρe ρp : ℝ) : ℝ :=
  (glFree (w.αe P T) (w.βe P T) ρe + w.me * ρe * slipE w R Ω f n ^ 2) +
    (glFree (w.αp P T) (w.βp P T) ρp + w.mp * ρp * slipP w R Ω f k ^ 2)

/-- All energies available at rotation rate `Ω`, over every flux, all winding numbers and
    all condensate densities `≥ 0`. -/
def energies (w : World) (P T R Ω : ℝ) : Set ℝ :=
  {E | ∃ (f : ℝ) (n k : ℤ) (ρe ρp : ℝ), 0 ≤ ρe ∧ 0 ≤ ρp ∧
    E = ringEnergy w P T R Ω f n k ρe ρp}

/-- Lowest energy of the rotating ring when the flux is tuned as well as possible. -/
def groundEnergy (w : World) (P T R Ω : ℝ) : ℝ := sInf (energies w P T R Ω)

/-- The rotation rate `ħ / (2 (me + mp) R^2)`. -/
def stepRate (w : World) (R : ℝ) : ℝ := hbar / (2 * (w.me + w.mp) * R ^ 2)

/-- In some megabar metallic liquid state, for every ring radius `R`, the periods of the
    flux-minimised energy as a function of rotation rate are exactly the integer
    multiples of `ħ / (2 (me + mp) R^2)`. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∀ R : ℝ, 0 < R → ∀ τ : ℝ,
      (∀ Ω : ℝ, groundEnergy w P T R (Ω + τ) = groundEnergy w P T R Ω) ↔
        ∃ j : ℤ, τ = (j : ℝ) * stepRate w R

-- @@ Proof
theorem hbar_pos : 0 < hbar := by
  unfold hbar
  exact div_pos (by norm_num) (by positivity)

theorem mp_pos (w : World) : 0 < w.mp := w.me_pos.trans w.me_lt_mp

theorem stepRate_pos (w : World) {R : ℝ} (hR : 0 < R) : 0 < stepRate w R := by
  have h1 := w.me_pos
  have h2 := mp_pos w
  unfold stepRate
  exact div_pos hbar_pos (by positivity)

theorem mul_div_self' (a b : ℝ) (hb : b ≠ 0) : b * (a / b) = a := by
  field_simp

/-! Condensation and the rest density -/

theorem cond_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  have hα' : 0 ≤ α := not_lt.mp hα
  apply h
  intro σ hσ
  have h1 : 0 ≤ α * σ := mul_nonneg hα' hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := by positivity
  have h0 : glFree α β 0 = 0 := by simp [glFree]
  rw [h0]
  unfold glFree
  linarith

theorem exists_rest {α β : ℝ} (hβ : 0 < β) (h : α < 0) :
    ∃ r : ℝ, 0 < r ∧ α = -(β * r) := by
  refine ⟨-α / β, div_pos (by linarith) hβ, ?_⟩
  have h1 : β * (-α / β) = -α := mul_div_self' (-α) β hβ.ne'
  rw [h1, neg_neg]

theorem glFree_eq {α β r : ℝ} (hα : α = -(β * r)) (ρ : ℝ) :
    glFree α β ρ = glFree α β r + β / 2 * (ρ - r) ^ 2 := by
  unfold glFree
  rw [hα]
  ring

theorem rest_min {α β r : ℝ} (hβ : 0 < β) (hα : α = -(β * r)) (σ : ℝ) :
    glFree α β r ≤ glFree α β σ := by
  have h := glFree_eq hα σ
  have h3 : 0 ≤ β / 2 * (σ - r) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem rest_exists {α β : ℝ} (hβ : 0 < β) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ σ : ℝ, 0 ≤ σ → glFree α β r ≤ glFree α β σ) ∧
      (¬ GLCondensed α β → r = 0) := by
  by_cases h : GLCondensed α β
  · obtain ⟨r, hr, hα⟩ := exists_rest hβ (cond_neg hβ h)
    exact ⟨r, hr.le, fun σ _ => rest_min hβ hα σ, fun hn => absurd h hn⟩
  · exact ⟨0, le_refl _, Classical.byContradiction fun hc => h hc, fun _ => rfl⟩

/-- A condensed species that slips pays a fixed energy, whatever its density. -/
theorem gap {α β r κ : ℝ} (hβ : 0 < β) (hr : 0 < r) (hα : α = -(β * r)) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ c : ℝ, 0 ≤ ρ → κ ≤ c →
      glFree α β r + δ ≤ glFree α β ρ + c * ρ := by
  refine ⟨min (κ * r / 2) (β * r ^ 2 / 8), lt_min (by positivity) (by positivity), ?_⟩
  intro ρ c hρ hc
  have e := glFree_eq hα ρ
  have hc0 : 0 ≤ c := hκ.le.trans hc
  rcases le_total (r / 2) ρ with h | h
  · have h1 : κ * (r / 2) ≤ c * ρ := mul_le_mul hc h (by positivity) hc0
    have h2 := min_le_left (κ * r / 2) (β * r ^ 2 / 8)
    have h3 : 0 ≤ β / 2 * (ρ - r) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have h1 : 0 ≤ c * ρ := mul_nonneg hc0 hρ
    have h2 := min_le_right (κ * r / 2) (β * r ^ 2 / 8)
    have h4 : (r / 2) ^ 2 ≤ (ρ - r) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ 3 * r / 2 - ρ)]
    have h5 : β * (r / 2) ^ 2 ≤ β * (ρ - r) ^ 2 := mul_le_mul_of_nonneg_left h4 hβ.le
    have h3 : β * r ^ 2 / 8 ≤ β / 2 * (ρ - r) ^ 2 := by nlinarith [h5]
    linarith

/-! The set of available energies -/

theorem mem_energies (w : World) (P T R Ω E : ℝ) :
    E ∈ energies w P T R Ω ↔ ∃ (f : ℝ) (n k : ℤ) (ρe ρp : ℝ), 0 ≤ ρe ∧ 0 ≤ ρp ∧
      E = ringEnergy w P T R Ω f n k ρe ρp := Iff.rfl

theorem energies_nonempty (w : World) (P T R Ω : ℝ) : (energies w P T R Ω).Nonempty :=
  ⟨ringEnergy w P T R Ω 0 0 0 0 0,
    (mem_energies w P T R Ω _).mpr ⟨0, 0, 0, 0, 0, le_refl _, le_refl _, rfl⟩⟩

theorem ground_eq (w : World) (P T R Ω re rp : ℝ)
    (h1 : ∀ σ : ℝ, 0 ≤ σ →
      glFree (w.αe P T) (w.βe P T) re ≤ glFree (w.αe P T) (w.βe P T) σ)
    (h2 : ∀ σ : ℝ, 0 ≤ σ →
      glFree (w.αp P T) (w.βp P T) rp ≤ glFree (w.αp P T) (w.βp P T) σ)
    (hre : 0 ≤ re) (hrp : 0 ≤ rp) (f : ℝ) (n k : ℤ)
    (he : re * slipE w R Ω f n ^ 2 = 0) (hp : rp * slipP w R Ω f k ^ 2 = 0) :
    groundEnergy w P T R Ω =
      glFree (w.αe P T) (w.βe P T) re + glFree (w.αp P T) (w.βp P T) rp := by
  unfold groundEnergy
  apply IsLeast.csInf_eq
  constructor
  · refine (mem_energies w P T R Ω _).mpr ⟨f, n, k, re, rp, hre, hrp, ?_⟩
    unfold ringEnergy
    linear_combination (-w.me) * he - w.mp * hp
  · intro E hE
    obtain ⟨f', n', k', ρe, ρp, h3, h4, h5⟩ := (mem_energies w P T R Ω E).mp hE
    rw [h5]
    unfold ringEnergy
    have a : 0 ≤ w.me * ρe * slipE w R Ω f' n' ^ 2 :=
      mul_nonneg (mul_nonneg w.me_pos.le h3) (sq_nonneg _)
    have b : 0 ≤ w.mp * ρp * slipP w R Ω f' k' ^ 2 :=
      mul_nonneg (mul_nonneg (mp_pos w).le h4) (sq_nonneg _)
    have c := h1 ρe h3
    have d := h2 ρp h4
    linarith

theorem ground_zero (w : World) (P T R re rp : ℝ)
    (h1 : ∀ σ : ℝ, 0 ≤ σ →
      glFree (w.αe P T) (w.βe P T) re ≤ glFree (w.αe P T) (w.βe P T) σ)
    (h2 : ∀ σ : ℝ, 0 ≤ σ →
      glFree (w.αp P T) (w.βp P T) rp ≤ glFree (w.αp P T) (w.βp P T) σ)
    (hre : 0 ≤ re) (hrp : 0 ≤ rp) :
    groundEnergy w P T R 0 =
      glFree (w.αe P T) (w.βe P T) re + glFree (w.αp P T) (w.βp P T) rp :=
  ground_eq w P T R 0 re rp h1 h2 hre hrp 0 0 0 (by simp [slipE]) (by simp [slipP])

/-! Multiples of the step rate are periods -/

theorem alg_step (h m M R j : ℝ) (hm : m ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) :
    h * (j * (m / M)) / (2 * m * R) = j * (h / (2 * M * R ^ 2)) * R := by
  field_simp

theorem alg_shiftE (h a X R Ω f n j D : ℝ) (ke : h * (j * a) / D = j * X * R) :
    h * (n + (f + j * a)) / D - (Ω + j * X) * R = h * (n + f) / D - Ω * R := by
  linear_combination ke

theorem alg_shiftP (h a b X R Ω f k j D : ℝ) (hab : a + b = 1)
    (kp : h * (j * b) / D = j * X * R) :
    h * ((k + j) - (f + j * a)) / D - (Ω + j * X) * R = h * (k - f) / D - Ω * R := by
  linear_combination kp - (h * j / D) * hab

theorem slipE_shift (w : World) {R : ℝ} (hR : 0 < R) (Ω f : ℝ) (n j : ℤ) :
    slipE w R (Ω + (j : ℝ) * stepRate w R) (f + (j : ℝ) * (w.me / (w.me + w.mp))) n
      = slipE w R Ω f n := by
  have hM : w.me + w.mp ≠ 0 := (add_pos w.me_pos (mp_pos w)).ne'
  unfold slipE stepRate
  exact alg_shiftE _ _ _ _ _ _ _ _ _
    (alg_step hbar w.me (w.me + w.mp) R j w.me_pos.ne' hM hR.ne')

theorem slipP_shift (w : World) {R : ℝ} (hR : 0 < R) (Ω f : ℝ) (k j : ℤ) :
    slipP w R (Ω + (j : ℝ) * stepRate w R) (f + (j : ℝ) * (w.me / (w.me + w.mp))) (k + j)
      = slipP w R Ω f k := by
  have hM : w.me + w.mp ≠ 0 := (add_pos w.me_pos (mp_pos w)).ne'
  have hab : w.me / (w.me + w.mp) + w.mp / (w.me + w.mp) = 1 := by
    rw [← add_div, div_self hM]
  unfold slipP stepRate
  rw [Int.cast_add]
  exact alg_shiftP _ _ _ _ _ _ _ _ _ _ hab
    (alg_step hbar w.mp (w.me + w.mp) R j (mp_pos w).ne' hM hR.ne')

theorem energies_sub (w : World) (P T : ℝ) {R : ℝ} (hR : 0 < R) (Ω : ℝ) (j : ℤ) :
    energies w P T R Ω ⊆ energies w P T R (Ω + (j : ℝ) * stepRate w R) := by
  intro E hE
  obtain ⟨f, n, k, ρe, ρp, h3, h4, h5⟩ := (mem_energies w P T R Ω E).mp hE
  refine (mem_energies w P T R _ E).mpr
    ⟨f + (j : ℝ) * (w.me / (w.me + w.mp)), n, k + j, ρe, ρp, h3, h4, ?_⟩
  rw [h5]
  unfold ringEnergy
  rw [slipE_shift w hR, slipP_shift w hR]

theorem ground_shift (w : World) (P T : ℝ) {R : ℝ} (hR : 0 < R) (Ω : ℝ) (j : ℤ) :
    groundEnergy w P T R (Ω + (j : ℝ) * stepRate w R) = groundEnergy w P T R Ω := by
  have h1 := energies_sub w P T hR Ω j
  have h2 := energies_sub w P T hR (Ω + (j : ℝ) * stepRate w R) (-j)
  have h3 : Ω + (j : ℝ) * stepRate w R + ((-j : ℤ) : ℝ) * stepRate w R = Ω := by
    push_cast
    ring
  rw [h3] at h2
  unfold groundEnergy
  rw [Set.Subset.antisymm h2 h1]

/-! Off the multiples, some species must slip -/

theorem alg_slip (h m R y Ω : ℝ) (hm : m ≠ 0) (hR : R ≠ 0) :
    2 * m * R * (h * y / (2 * m * R) - Ω * R) = h * y - 2 * m * R ^ 2 * Ω := by
  have hD : 2 * m * R ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hR
  have h1 : 2 * m * R * (h * y / (2 * m * R)) = h * y := mul_div_self' _ _ hD
  rw [mul_sub, h1]
  ring

theorem slip_sum (w : World) {R : ℝ} (hR : 0 < R) (Ω f : ℝ) (n k : ℤ) :
    2 * w.me * R * slipE w R Ω f n + 2 * w.mp * R * slipP w R Ω f k
      = hbar * ((n : ℝ) + (k : ℝ)) - 2 * (w.me + w.mp) * R ^ 2 * Ω := by
  unfold slipE slipP
  rw [alg_slip hbar w.me R _ Ω w.me_pos.ne' hR.ne',
    alg_slip hbar w.mp R _ Ω (mp_pos w).ne' hR.ne']
  ring

theorem core {me mp R κ q s t S : ℝ} (hme : 0 < me) (hmp : 0 < mp) (hR : 0 < R)
    (hκ : 8 * R ^ 2 * (me + mp) * κ = q) (hS : 2 * me * R * s + 2 * mp * R * t = S)
    (hq : q ≤ S ^ 2) : κ ≤ me * s ^ 2 ∨ κ ≤ mp * t ^ 2 := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨ha, hb⟩ := hcon
  have h1 : me * (me * s ^ 2) < me * κ := mul_lt_mul_of_pos_left ha hme
  have h2 : mp * (mp * t ^ 2) < mp * κ := mul_lt_mul_of_pos_left hb hmp
  have h3 : me * (me * s ^ 2) + mp * (mp * t ^ 2) < (me + mp) * κ := by
    rw [add_mul]
    exact add_lt_add h1 h2
  have h8 : 0 < 8 * R ^ 2 := by positivity
  have h4 : 8 * R ^ 2 * (me * (me * s ^ 2) + mp * (mp * t ^ 2))
      < 8 * R ^ 2 * ((me + mp) * κ) := mul_lt_mul_of_pos_left h3 h8
  have h5 : 8 * R ^ 2 * ((me + mp) * κ) = q := by
    rw [← hκ]
    ring
  have h6 : S ^ 2 + (2 * me * R * s - 2 * mp * R * t) ^ 2
      = 8 * R ^ 2 * (me * (me * s ^ 2) + mp * (mp * t ^ 2)) := by
    rw [← hS]
    ring
  have h7 := sq_nonneg (2 * me * R * s - 2 * mp * R * t)
  linarith

theorem dist_int (x : ℝ) (hx : ∀ j : ℤ, x ≠ (j : ℝ)) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ m : ℤ, Q ≤ (x - (m : ℝ)) ^ 2 := by
  have hne : x - ((round x : ℤ) : ℝ) ≠ 0 := sub_ne_zero.mpr (hx (round x))
  refine ⟨(x - ((round x : ℤ) : ℝ)) ^ 2,
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)), ?_⟩
  intro m
  exact sq_le_sq.mpr (round_le x m)

theorem slip_gap (w : World) {R : ℝ} (hR : 0 < R) (Ω : ℝ)
    (hΩ : ¬ ∃ j : ℤ, Ω = (j : ℝ) * stepRate w R) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (f : ℝ) (n k : ℤ),
      κ ≤ w.me * slipE w R Ω f n ^ 2 ∨ κ ≤ w.mp * slipP w R Ω f k ^ 2 := by
  have hme := w.me_pos
  have hmp := mp_pos w
  have hh := hbar_pos
  have hX := stepRate_pos w hR
  have hM : 0 < w.me + w.mp := add_pos hme hmp
  have hstep : 2 * (w.me + w.mp) * R ^ 2 * stepRate w R = hbar := by
    unfold stepRate
    exact mul_div_self' _ _ (by positivity)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Ω = x * stepRate w R := by
    refine ⟨Ω / stepRate w R, ?_⟩
    rw [mul_comm]
    exact (mul_div_self' _ _ hX.ne').symm
  have hxj : ∀ j : ℤ, x ≠ (j : ℝ) := by
    intro j hj
    exact hΩ ⟨j, by rw [hx, hj]⟩
  obtain ⟨Q, hQ, hQm⟩ := dist_int x hxj
  have hD : 0 < 8 * R ^ 2 * (w.me + w.mp) := by positivity
  have hN : 0 < hbar ^ 2 * Q := by positivity
  refine ⟨hbar ^ 2 * Q / (8 * R ^ 2 * (w.me + w.mp)), div_pos hN hD, ?_⟩
  intro f n k
  have hS : 2 * w.me * R * slipE w R Ω f n + 2 * w.mp * R * slipP w R Ω f k
      = hbar * (((n : ℝ) + (k : ℝ)) - x) := by
    rw [slip_sum w hR Ω f n k, hx]
    linear_combination (-x) * hstep
  have hq : hbar ^ 2 * Q ≤ (hbar * (((n : ℝ) + (k : ℝ)) - x)) ^ 2 := by
    have h1 := hQm (n + k)
    rw [Int.cast_add] at h1
    have h2 : hbar ^ 2 * Q ≤ hbar ^ 2 * (x - ((n : ℝ) + (k : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg hbar)
    have h3 : (hbar * (((n : ℝ) + (k : ℝ)) - x)) ^ 2
        = hbar ^ 2 * (x - ((n : ℝ) + (k : ℝ))) ^ 2 := by ring
    rw [h3]
    exact h2
  exact core hme hmp hR (mul_div_self' _ _ hD.ne') hS hq

/-- With both species condensed, the energy is strictly above its rest value
    at every rotation rate that is not a multiple of the step rate. -/
theorem ground_lt (w : World) (P T : ℝ) {R : ℝ} (hR : 0 < R)
    (he : w.αe P T < 0) (hp : w.αp P T < 0) (Ω : ℝ)
    (hΩ : ¬ ∃ j : ℤ, Ω = (j : ℝ) * stepRate w R) :
    groundEnergy w P T R 0 < groundEnergy w P T R Ω := by
  obtain ⟨re, hre, hαe⟩ := exists_rest (w.βe_pos P T) he
  obtain ⟨rp, hrp, hαp⟩ := exists_rest (w.βp_pos P T) hp
  have minE := rest_min (w.βe_pos P T) hαe
  have minP := rest_min (w.βp_pos P T) hαp
  have h0 := ground_zero w P T R re rp (fun σ _ => minE σ) (fun σ _ => minP σ)
    hre.le hrp.le
  obtain ⟨κ, hκ, hsl⟩ := slip_gap w hR Ω hΩ
  obtain ⟨δe, hδe, gapE⟩ := gap (w.βe_pos P T) hre hαe hκ
  obtain ⟨δp, hδp, gapP⟩ := gap (w.βp_pos P T) hrp hαp hκ
  have hlow : glFree (w.αe P T) (w.βe P T) re + glFree (w.αp P T) (w.βp P T) rp
      + min δe δp ≤ groundEnergy w P T R Ω := by
    unfold groundEnergy
    apply le_csInf (energies_nonempty w P T R Ω)
    intro E hE
    obtain ⟨f, n, k, ρe, ρp, h3, h4, h5⟩ := (mem_energies w P T R Ω E).mp hE
    rw [h5]
    unfold ringEnergy
    rcases hsl f n k with h | h
    · have a := gapE ρe _ h3 h
      have b := minP ρp
      have c : 0 ≤ w.mp * ρp * slipP w R Ω f k ^ 2 :=
        mul_nonneg (mul_nonneg (mp_pos w).le h4) (sq_nonneg _)
      have d := min_le_left δe δp
      have e : w.me * slipE w R Ω f n ^ 2 * ρe = w.me * ρe * slipE w R Ω f n ^ 2 := by ring
      rw [e] at a
      linarith
    · have a := gapP ρp _ h4 h
      have b := minE ρe
      have c : 0 ≤ w.me * ρe * slipE w R Ω f n ^ 2 :=
        mul_nonneg (mul_nonneg w.me_pos.le h3) (sq_nonneg _)
      have d := min_le_right δe δp
      have e : w.mp * slipP w R Ω f k ^ 2 * ρp = w.mp * ρp * slipP w R Ω f k ^ 2 := by ring
      rw [e] at a
      linarith
  have hmin := lt_min hδe hδp
  rw [h0]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨P, T, hP, hT, hl, hm, hce, hcp⟩ := hw
  have he := cond_neg (w.βe_pos P T) hce
  have hp := cond_neg (w.βp_pos P T) hcp
  refine ⟨P, T, hP, hT, hl, hm, ?_⟩
  intro R hR τ
  constructor
  · intro hper
    by_contra hn
    have h1 := ground_lt w P T hR he hp τ hn
    have h2 := hper 0
    rw [zero_add] at h2
    linarith
  · intro hj Ω
    obtain ⟨j, hj⟩ := hj
    rw [hj]
    exact ground_shift w P T hR Ω j

/-! If a species is not condensed, flux hides every rotation -/

theorem alg_cancel (h m R Ω : ℝ) (hh : h ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) :
    h * (2 * m * R ^ 2 * Ω / h) / (2 * m * R) - Ω * R = 0 := by
  have hD : 2 * m * R ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hR
  have e1 : h * (2 * m * R ^ 2 * Ω / h) = 2 * m * R ^ 2 * Ω := mul_div_self' _ _ hh
  have e2 : 2 * m * R ^ 2 * Ω / (2 * m * R) = Ω * R := (div_eq_iff hD).mpr (by ring)
  rw [e1, e2, sub_self]

theorem slipE_zero (w : World) {R : ℝ} (hR : 0 < R) (Ω : ℝ) :
    slipE w R Ω (2 * w.me * R ^ 2 * Ω / hbar) 0 = 0 := by
  unfold slipE
  rw [Int.cast_zero, zero_add]
  exact alg_cancel hbar w.me R Ω hbar_pos.ne' w.me_pos.ne' hR.ne'

theorem slipP_zero (w : World) {R : ℝ} (hR : 0 < R) (Ω : ℝ) :
    slipP w R Ω (-(2 * w.mp * R ^ 2 * Ω / hbar)) 0 = 0 := by
  unfold slipP
  rw [Int.cast_zero, zero_sub, neg_neg]
  exact alg_cancel hbar w.mp R Ω hbar_pos.ne' (mp_pos w).ne' hR.ne'

theorem ground_const (w : World) (P T : ℝ) {R : ℝ} (hR : 0 < R)
    (h : ¬ (GLCondensed (w.αe P T) (w.βe P T) ∧ GLCondensed (w.αp P T) (w.βp P T)))
    (Ω : ℝ) : groundEnergy w P T R Ω = groundEnergy w P T R 0 := by
  obtain ⟨re, hre, minE, zE⟩ := rest_exists (α := w.αe P T) (w.βe_pos P T)
  obtain ⟨rp, hrp, minP, zP⟩ := rest_exists (α := w.αp P T) (w.βp_pos P T)
  have h0 := ground_zero w P T R re rp minE minP hre hrp
  rw [h0]
  rcases not_and_or.mp h with hn | hn
  · have hr := zE hn
    exact ground_eq w P T R Ω re rp minE minP hre hrp
      (-(2 * w.mp * R ^ 2 * Ω / hbar)) 0 0
      (by rw [hr, zero_mul])
      (by rw [slipP_zero w hR Ω]; ring)
  · have hr := zP hn
    exact ground_eq w P T R Ω re rp minE minP hre hrp
      (2 * w.me * R ^ 2 * Ω / hbar) 0 0
      (by rw [slipE_zero w hR Ω]; ring)
      (by rw [hr, zero_mul])

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hw
  obtain ⟨P, T, hP, hT, hl, hm, hper⟩ := hw
  refine ⟨P, T, hP, hT, hl, hm, ?_⟩
  by_contra hc
  have hconst := ground_const w P T (R := 1) one_pos hc
  obtain ⟨j, hj⟩ := (hper 1 one_pos (stepRate w 1 / 2)).mp
    (fun Ω => (hconst _).trans (hconst Ω).symm)
  have hX : 0 < stepRate w 1 := stepRate_pos w one_pos
  have h1 : (2 * (j : ℝ) - 1) * stepRate w 1 = 0 := by linarith
  have h2 : 2 * (j : ℝ) - 1 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hX.ne'
  have h3 : 2 * (j : ℝ) = 1 := by linarith
  have h4 : 2 * j = 1 := by exact_mod_cast h3
  omega

/-- A megabar metallic liquid with condensed electrons and uncondensed protons
    does not have the result. -/
theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  intro h
  obtain ⟨P, T, _, _, _, _, _, hp⟩ := reverse _ h
  have h1 : (1 : ℝ) < 0 := cond_neg (α := 1) (β := 1) one_pos hp
  linarith
