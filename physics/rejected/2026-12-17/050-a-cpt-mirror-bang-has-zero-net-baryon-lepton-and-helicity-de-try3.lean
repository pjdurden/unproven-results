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
/-- Net density of a species charge `q` at conformal time `τ`. -/
def netDensity (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netDensity w (fun s => (w.baryon s : ℝ)) (-τ)
      = - netDensity w (fun s => (w.baryon s : ℝ)) τ) ∧
  (∀ τ : ℝ, netDensity w (fun s => (w.lepton s : ℝ)) (-τ)
      = - netDensity w (fun s => (w.lepton s : ℝ)) τ) ∧
  (∀ τ : ℝ, netDensity w (fun s => (w.helicity s : ℝ)) (-τ)
      = - netDensity w (fun s => (w.helicity s : ℝ)) τ) ∧
  netDensity w (fun s => (w.baryon s : ℝ)) 0 = 0 ∧
  netDensity w (fun s => (w.lepton s : ℝ)) 0 = 0 ∧
  netDensity w (fun s => (w.helicity s : ℝ)) 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)

-- @@ Proof
lemma netDensity_odd (w : World) (h : Hypothesis w) (q : Fin w.n → ℝ)
    (hq : ∀ s, q (w.conj s) = - q s) (τ : ℝ) :
    netDensity w q (-τ) = - netDensity w q τ := by
  have hre := Equiv.sum_comp
    (⟨w.conj, w.conj, w.conj_invol, w.conj_invol⟩ : Fin w.n ≃ Fin w.n)
    (fun t => q (w.conj t) * w.density t τ)
  simp only [Equiv.coe_fn_mk, w.conj_invol] at hre
  unfold netDensity
  calc ∑ s, q s * w.density s (-τ) = ∑ s, q s * w.density (w.conj s) τ :=
        Finset.sum_congr rfl (fun s _ => by rw [h.2.1 s τ])
    _ = ∑ s, q (w.conj s) * w.density s τ := hre
    _ = - ∑ s, q s * w.density s τ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun s _ => by rw [hq s, neg_mul])

lemma netDensity_bang (w : World) (h : Hypothesis w) (q : Fin w.n → ℝ)
    (hq : ∀ s, q (w.conj s) = - q s) : netDensity w q 0 = 0 := by
  have := netDensity_odd w h q hq 0
  rw [neg_zero] at this
  linarith

lemma entropy_mirror (w : World) (h : Hypothesis w) (x : ℝ) :
    w.entropy x = w.entropy (-x) := by
  have := h.2.2 (-x)
  rwa [neg_neg] at this

lemma baryon_odd (w : World) : ∀ s, ((w.baryon (w.conj s) : ℚ) : ℝ) = - ((w.baryon s : ℚ) : ℝ) :=
  fun s => by simp [w.baryon_conj]

lemma lepton_odd (w : World) : ∀ s, ((w.lepton (w.conj s) : ℚ) : ℝ) = - ((w.lepton s : ℚ) : ℝ) :=
  fun s => by simp [w.lepton_conj]

lemma helicity_odd (w : World) :
    ∀ s, ((w.helicity (w.conj s) : ℤ) : ℝ) = - ((w.helicity s : ℤ) : ℝ) :=
  fun s => by simp [w.helicity_conj]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  refine ⟨fun τ => netDensity_odd w h _ (baryon_odd w) τ,
    fun τ => netDensity_odd w h _ (lepton_odd w) τ,
    fun τ => netDensity_odd w h _ (helicity_odd w) τ,
    netDensity_bang w h _ (baryon_odd w),
    netDensity_bang w h _ (lepton_odd w),
    netDensity_bang w h _ (helicity_odd w), ?_, ?_⟩
  · intro τ
    rcases le_total 0 τ with hτ | hτ
    · exact w.second_law (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ) hτ
    · rw [entropy_mirror w h τ]
      exact w.second_law (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith))
        (by linarith)
  · intro x hx y hy hxy
    have hx' : x ≤ 0 := hx
    have hy' : y ≤ 0 := hy
    rw [entropy_mirror w h x, entropy_mirror w h y]
    exact w.second_law (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith)

/-- A toy universe whose entropy keeps rising through the Bang: no mirror. -/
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
  second_law := by
    intro x _ y _ hxy
    exact hxy

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wArrow, fun h => ?_⟩
  have h7 := h.2.2.2.2.2.2.1 (-1)
  change (0 : ℝ) ≤ -1 at h7
  norm_num at h7
