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
/-- Net density of a per-species charge `q` at conformal time `τ`. -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def netBaryon (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.baryon s : ℝ)) τ
def netLepton (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.lepton s : ℝ)) τ
def netHelicity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => (w.helicity s : ℝ)) τ
def massDensity (w : World) (τ : ℝ) : ℝ := netCharge w (fun s => w.mass s) τ

/-- C-odd net densities are odd in conformal time and vanish at the Bang,
the rest-mass density is even, and the Bang is a global entropy minimum. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  (∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ) ∧
  (∀ τ : ℝ, netHelicity w (-τ) = - netHelicity w τ) ∧
  (∀ τ : ℝ, massDensity w (-τ) = massDensity w τ) ∧
  netBaryon w 0 = 0 ∧ netLepton w 0 = 0 ∧ netHelicity w 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ)

-- @@ Proof
theorem sum_conj (w : World) (f : Fin w.n → ℝ) :
    ∑ s, f (w.conj s) = ∑ s, f s := by
  first
  | exact Fintype.sum_bijective w.conj (Function.Involutive.bijective w.conj_invol)
      (fun s => f (w.conj s)) f (fun _ => rfl)
  | exact Equiv.sum_comp (Function.Involutive.toPerm w.conj w.conj_invol) f

theorem charge_odd (w : World) (h : Hypothesis w) (q : Fin w.n → ℝ)
    (hq : ∀ s, q (w.conj s) = - q s) (τ : ℝ) :
    netCharge w q (-τ) = - netCharge w q τ := by
  unfold netCharge
  have e1 : ∑ s, q s * w.density s (-τ) = ∑ s, q s * w.density (w.conj s) τ := by
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [h.2.1 s τ]
  have e2 := sum_conj w (fun s => q s * w.density (w.conj s) τ)
  simp only [w.conj_invol, hq, neg_mul, Finset.sum_neg_distrib] at e2
  rw [e1, ← e2]

theorem charge_even (w : World) (h : Hypothesis w) (q : Fin w.n → ℝ)
    (hq : ∀ s, q (w.conj s) = q s) (τ : ℝ) :
    netCharge w q (-τ) = netCharge w q τ := by
  unfold netCharge
  have e1 : ∑ s, q s * w.density s (-τ) = ∑ s, q s * w.density (w.conj s) τ := by
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [h.2.1 s τ]
  have e2 := sum_conj w (fun s => q s * w.density (w.conj s) τ)
  simp only [w.conj_invol, hq] at e2
  rw [e1, ← e2]

theorem odd_zero (f : ℝ → ℝ) (hf : ∀ τ, f (-τ) = - f τ) : f 0 = 0 := by
  have := hf 0
  rw [neg_zero] at this
  linarith

theorem entropy_min (w : World) (h : Hypothesis w) (τ : ℝ) :
    w.entropy 0 ≤ w.entropy τ := by
  by_cases hτ : (0:ℝ) ≤ τ
  · exact w.second_law (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ) hτ
  · have hneg : τ < 0 := not_le.mp hτ
    rw [← h.2.2 τ]
    have hτ' : (0:ℝ) ≤ -τ := by linarith
    exact w.second_law (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ') hτ'

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hB : ∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ := fun τ =>
    charge_odd w h _ (fun s => by rw [w.baryon_conj, Rat.cast_neg]) τ
  have hL : ∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ := fun τ =>
    charge_odd w h _ (fun s => by rw [w.lepton_conj, Rat.cast_neg]) τ
  have hH : ∀ τ : ℝ, netHelicity w (-τ) = - netHelicity w τ := fun τ =>
    charge_odd w h _ (fun s => by rw [w.helicity_conj, Int.cast_neg]) τ
  have hM : ∀ τ : ℝ, massDensity w (-τ) = massDensity w τ := fun τ =>
    charge_even w h _ (fun s => w.mass_conj s) τ
  exact ⟨hB, hL, hH, hM, odd_zero _ hB, odd_zero _ hL, odd_zero _ hH,
    entropy_min w h⟩

/-- A world whose entropy grows monotonically through the Bang. -/
def wArrow : World where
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
  entropy := fun τ => τ
  second_law := monotone_id.monotoneOn _

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wArrow, ?_⟩
  intro h
  have h1 : (0:ℝ) ≤ -1 := h.2.2.2.2.2.2.2 (-1)
  norm_num at h1

/-- A world containing only baryons, never antibaryons. -/
def wAsym : World where
  n := 2
  conj := (![1, 0] : Fin 2 → Fin 2)
  conj_invol := by
    intro s
    fin_cases s <;> rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := (![1, -1] : Fin 2 → ℚ)
  baryon_conj := by
    intro s
    fin_cases s <;> simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => τ
  a_bang := rfl
  a_pos := fun _ h => h
  density := fun s _ => (![1, 0] : Fin 2 → ℝ) s
  density_nonneg := by
    intro s τ
    fin_cases s <;> simp
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs_charge : ¬ Result wAsym := by
  intro h
  have h5 : netBaryon wAsym 0 = 0 := h.2.2.2.2.1
  have h6 : (∑ s : Fin 2, (((![(1:ℚ), -1] : Fin 2 → ℚ) s : ℚ) : ℝ) *
      (![(1:ℝ), 0] : Fin 2 → ℝ) s) = 0 := h5
  simp [Fin.sum_univ_two] at h6
