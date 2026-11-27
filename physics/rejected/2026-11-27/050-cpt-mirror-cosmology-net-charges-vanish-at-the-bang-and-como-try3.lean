-- @@ Hyp
/-
  Hypothesis 50 (Boyle, Finn, Turok 2018, arXiv:1803.08928): the universe is one half of a
  CPT-symmetric pair. The Bang sits at conformal time τ = 0, and the τ < 0 branch is the
  CPT image of the τ > 0 branch: an antimatter universe running backward in time.

  The World holds kinematic data and standard modelling assumptions only:
  * a finite list of particle species, with the particle ↔ antiparticle map `conj`.
    CPT-theorem facts about single particles are fields: conj preserves mass and flips
    helicity, baryon number and lepton number.
  * a scale factor `a` in conformal time that vanishes at the Bang and is positive after it.
    Before the Bang it is left unconstrained.
  * number densities for each species, and a total entropy that obeys the second law on
    our side (τ ≥ 0).
  * labels for neutrinos and dark-matter species, so that consequences can be stated.
  The World does NOT impose any relation between the τ < 0 and τ > 0 branches.
  That relation is the hypothesis.
-/

structure World : Type where
  /-- number of particle species -/
  n : ℕ
  /-- particle ↦ antiparticle (C conjugation on species labels) -/
  conj : Fin n → Fin n
  conj_invol : ∀ s, conj (conj s) = s
  /-- rest mass in GeV -/
  mass : Fin n → ℝ
  mass_nonneg : ∀ s, 0 ≤ mass s
  mass_conj : ∀ s, mass (conj s) = mass s
  /-- helicity / handedness (in units of ½): CPT maps left-handed to right-handed antiparticle -/
  helicity : Fin n → ℤ
  helicity_conj : ∀ s, helicity (conj s) = - helicity s
  /-- baryon and lepton numbers -/
  baryon : Fin n → ℚ
  baryon_conj : ∀ s, baryon (conj s) = - baryon s
  lepton : Fin n → ℚ
  lepton_conj : ∀ s, lepton (conj s) = - lepton s
  /-- species labels -/
  isNeutrino : Fin n → Bool
  neutrino_conj : ∀ s, isNeutrino (conj s) = isNeutrino s
  isDarkMatter : Fin n → Bool
  /-- FLRW scale factor as a function of conformal time τ; Bang at τ = 0 -/
  a : ℝ → ℝ
  a_bang : a 0 = 0
  a_pos : ∀ τ, 0 < τ → 0 < a τ
  /-- number density of each species at conformal time τ -/
  density : Fin n → ℝ → ℝ
  density_nonneg : ∀ s τ, 0 ≤ density s τ
  /-- total entropy at conformal time τ; second law on our side of the Bang -/
  entropy : ℝ → ℝ
  second_law : MonotoneOn entropy (Set.Ici 0)

/-- The universe and its pre-Bang partner form a CPT-symmetric pair. Reflecting about the
Bang (τ ↦ -τ) sends the cosmological state to its CPT image:
* the conformal-time scale factor is odd (the T/P part of the reflection through the Bang);
* every species before the Bang is present with exactly the abundance its antiparticle has
  at the mirrored time after the Bang (the C part: an antimatter universe);
* entropy is mirror-symmetric, so it grows away from the Bang in both directions, and on the
  other side time's arrow points backward. -/
def Hypothesis (w : World) : Prop :=
  (∀ τ : ℝ, w.a (-τ) = - w.a τ) ∧
  (∀ (s : Fin w.n) (τ : ℝ), w.density s (-τ) = w.density (w.conj s) τ) ∧
  (∀ τ : ℝ, w.entropy (-τ) = w.entropy τ)

/-- A CPT-symmetric toy universe: a(τ) = τ. -/
def wSym : World where
  n := 1
  conj := fun s => s
  conj_invol := fun _ => rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := fun _ => 0
  baryon_conj := fun _ => by simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => τ
  a_bang := rfl
  a_pos := fun _ h => h
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

/-- A universe that "bounces" (a(τ) = |τ|) and so is not a CPT mirror. -/
def wBounce : World where
  n := 1
  conj := fun s => s
  conj_invol := fun _ => rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := fun _ => 0
  baryon_conj := fun _ => by simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => |τ|
  a_bang := abs_zero
  a_pos := fun _ h => abs_pos.mpr (ne_of_gt h)
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem sat : ∃ w, Hypothesis w :=
  ⟨wSym, fun τ => by simp [wSym], fun _ _ => rfl, fun _ => rfl⟩

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨wBounce, ?_⟩
  intro h
  have h1 : |(-1 : ℝ)| = -|(1 : ℝ)| := h.1 1
  norm_num at h1

-- @@ Stmt
/-- net density of a species-level quantum number `q` at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def baryonQ (w : World) : Fin w.n → ℝ := fun s => (w.baryon s : ℝ)
def leptonQ (w : World) : Fin w.n → ℝ := fun s => (w.lepton s : ℝ)
def helicityQ (w : World) : Fin w.n → ℝ := fun s => (w.helicity s : ℝ)

def Result (w : World) : Prop :=
  (∀ τ : ℝ, (w.a (-τ)) ^ 3 * netCharge w (baryonQ w) (-τ)
      = (w.a τ) ^ 3 * netCharge w (baryonQ w) τ) ∧
  (∀ τ : ℝ, (w.a (-τ)) ^ 3 * netCharge w (leptonQ w) (-τ)
      = (w.a τ) ^ 3 * netCharge w (leptonQ w) τ) ∧
  netCharge w (baryonQ w) 0 = 0 ∧
  netCharge w (leptonQ w) 0 = 0 ∧
  netCharge w (helicityQ w) 0 = 0 ∧
  (∀ τ : ℝ, 0 < τ → 0 < netCharge w (baryonQ w) τ →
      netCharge w (baryonQ w) (-τ) < 0)

-- @@ Proof
lemma charge_odd (w : World)
    (hd : ∀ (s : Fin w.n) (τ : ℝ), w.density s (-τ) = w.density (w.conj s) τ)
    (q : Fin w.n → ℝ) (hq : ∀ s, q (w.conj s) = - q s) (τ : ℝ) :
    netCharge w q (-τ) = - netCharge w q τ := by
  unfold netCharge
  have hinv : Function.Involutive w.conj := w.conj_invol
  have e1 : ∑ s, q s * w.density s (-τ) = ∑ t, q (w.conj t) * w.density t τ :=
    Fintype.sum_bijective w.conj hinv.bijective _ _
      (fun s => by simp only [w.conj_invol, hd])
  rw [e1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [hq s, neg_mul]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨ha, hd, -⟩ := h
  have hB : ∀ s, baryonQ w (w.conj s) = - baryonQ w s := fun s => by
    simp [baryonQ, w.baryon_conj]
  have hL : ∀ s, leptonQ w (w.conj s) = - leptonQ w s := fun s => by
    simp [leptonQ, w.lepton_conj]
  have hH : ∀ s, helicityQ w (w.conj s) = - helicityQ w s := fun s => by
    simp [helicityQ, w.helicity_conj]
  have zero : ∀ q : Fin w.n → ℝ, (∀ s, q (w.conj s) = - q s) → netCharge w q 0 = 0 := by
    intro q hq
    have := charge_odd w hd q hq 0
    rw [neg_zero] at this
    linarith
  have como : ∀ q : Fin w.n → ℝ, (∀ s, q (w.conj s) = - q s) → ∀ τ : ℝ,
      (w.a (-τ)) ^ 3 * netCharge w q (-τ) = (w.a τ) ^ 3 * netCharge w q τ := by
    intro q hq τ
    rw [ha τ, charge_odd w hd q hq τ]
    ring
  refine ⟨como _ hB, como _ hL, zero _ hB, zero _ hL, zero _ hH, ?_⟩
  intro τ _ hpos
  rw [charge_odd w hd _ hB τ]
  linarith

/-- A baryon and its antibaryon with a frozen-in baryon excess at all times. -/
def wAsym : World where
  n := 2
  conj := ![1, 0]
  conj_invol := by intro s; fin_cases s <;> rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := ![1, -1]
  baryon_conj := by intro s; fin_cases s <;> simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => τ
  a_bang := rfl
  a_pos := fun _ h => h
  density := fun s _ => ![(1 : ℝ), 0] s
  density_nonneg := by intro s τ; fin_cases s <;> simp
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wAsym, fun h => ?_⟩
  unfold Result at h
  obtain ⟨-, -, h0, -⟩ := h
  have h1 : netCharge wAsym (baryonQ wAsym) 0 = 1 := by
    show ∑ s : Fin 2, (((![(1 : ℚ), -1] s : ℚ)) : ℝ) * ![(1 : ℝ), 0] s = 1
    simp [Fin.sum_univ_two]
  rw [h1] at h0
  norm_num at h0
