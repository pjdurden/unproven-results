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
/-- net baryon number density at conformal time τ -/
def netBaryon (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (w.baryon s : ℝ) * w.density s τ

/-- net lepton number density at conformal time τ -/
def netLepton (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (w.lepton s : ℝ) * w.density s τ

/-- net neutrino helicity density at conformal time τ -/
def netNuHelicity (w : World) (τ : ℝ) : ℝ :=
  ∑ s, (if w.isNeutrino s then (w.helicity s : ℝ) else 0) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netBaryon w (-τ) = - netBaryon w τ) ∧
  (∀ τ : ℝ, netLepton w (-τ) = - netLepton w τ) ∧
  (∀ τ : ℝ, netNuHelicity w (-τ) = - netNuHelicity w τ) ∧
  (netBaryon w 0 = 0 ∧ netLepton w 0 = 0 ∧ netNuHelicity w 0 = 0) ∧
  (∀ τ : ℝ, w.a (-τ) ^ 3 * netBaryon w (-τ) = w.a τ ^ 3 * netBaryon w τ)

-- @@ Proof
lemma odd_sum (w : World)
    (hd : ∀ (s : Fin w.n) (τ : ℝ), w.density s (-τ) = w.density (w.conj s) τ)
    (f : Fin w.n → ℝ) (hf : ∀ s, f (w.conj s) = - f s) (τ : ℝ) :
    ∑ s, f s * w.density s (-τ) = - ∑ s, f s * w.density s τ := by
  let e : Equiv.Perm (Fin w.n) := ⟨w.conj, w.conj, w.conj_invol, w.conj_invol⟩
  have step : ∀ s, f s * w.density s (-τ) = -(f (e s) * w.density (e s) τ) := by
    intro s
    show f s * w.density s (-τ) = -(f (w.conj s) * w.density (w.conj s) τ)
    rw [hd, hf]
    ring
  rw [Finset.sum_congr rfl (fun s _ => step s), Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp e (fun t => f t * w.density t τ)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨ha, hd, -⟩ := h
  have hB : ∀ τ, netBaryon w (-τ) = - netBaryon w τ := fun τ =>
    odd_sum w hd (fun s => (w.baryon s : ℝ)) (fun s => by simp [w.baryon_conj]) τ
  have hL : ∀ τ, netLepton w (-τ) = - netLepton w τ := fun τ =>
    odd_sum w hd (fun s => (w.lepton s : ℝ)) (fun s => by simp [w.lepton_conj]) τ
  have hN : ∀ τ, netNuHelicity w (-τ) = - netNuHelicity w τ := fun τ =>
    odd_sum w hd (fun s => if w.isNeutrino s then (w.helicity s : ℝ) else 0)
      (fun s => by
        simp only [w.neutrino_conj, w.helicity_conj]
        split_ifs <;> simp) τ
  refine ⟨hB, hL, hN, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0 := hB 0
    rw [neg_zero] at h0
    linarith
  · have h0 := hL 0
    rw [neg_zero] at h0
    linarith
  · have h0 := hN 0
    rw [neg_zero] at h0
    linarith
  · intro τ
    rw [ha, hB]
    ring

/-- species swap: baryon ↔ antibaryon -/
def cj : Fin 2 → Fin 2 := fun s => if s = 0 then 1 else 0
/-- baryon numbers +1, -1 -/
def bz : Fin 2 → ℤ := fun s => if s = 0 then 1 else -1
/-- only baryons present, no antibaryons -/
def dz : Fin 2 → ℕ := fun s => if s = 0 then 1 else 0

/-- A matter-dominated world with a net baryon number at the Bang. -/
def wB : World where
  n := 2
  conj := cj
  conj_invol := by decide
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := fun s => ((bz s : ℤ) : ℚ)
  baryon_conj := fun s => by
    have h : ∀ t : Fin 2, bz (cj t) = - bz t := by decide
    show ((bz (cj s) : ℤ) : ℚ) = -((bz s : ℤ) : ℚ)
    rw [h s, Int.cast_neg]
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => τ
  a_bang := rfl
  a_pos := fun _ h => h
  density := fun s _ => ((dz s : ℕ) : ℝ)
  density_nonneg := fun _ _ => Nat.cast_nonneg _
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wB, fun h => ?_⟩
  have h0 : netBaryon wB 0 = 0 := h.2.2.2.1.1
  have e : netBaryon wB 0 = 1 := by
    have b0 : bz 0 = 1 := by decide
    have b1 : bz 1 = -1 := by decide
    have d0 : dz 0 = 1 := by decide
    have d1 : dz 1 = 0 := by decide
    show ∑ s : Fin 2, (((bz s : ℤ) : ℚ) : ℝ) * ((dz s : ℕ) : ℝ) = 1
    rw [Fin.sum_univ_two, b0, b1, d0, d1]
    norm_num
  linarith
