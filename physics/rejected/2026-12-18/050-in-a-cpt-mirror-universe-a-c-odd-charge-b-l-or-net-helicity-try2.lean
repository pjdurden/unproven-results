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
/-- Net density of an additive charge `q` at conformal time τ. -/
def netDensity (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (q s : ℝ) * w.density s τ

/-- Comoving content of the charge: net density times physical comoving volume |a|³. -/
def comovingCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  |w.a τ| ^ 3 * netDensity w q τ

/-- Any C-odd charge whose comoving content takes one constant value at all τ ≠ 0
has zero net density everywhere after the Bang. -/
def Result (w : World) : Prop :=
  ∀ q : Fin w.n → ℚ, (∀ s, q (w.conj s) = - q s) →
    (∃ C : ℝ, ∀ τ : ℝ, τ ≠ 0 → comovingCharge w q τ = C) →
    ∀ τ : ℝ, 0 < τ → netDensity w q τ = 0

-- @@ Proof
lemma netDensity_neg (w : World) (h : Hypothesis w) (q : Fin w.n → ℚ)
    (hq : ∀ s, q (w.conj s) = - q s) (τ : ℝ) :
    netDensity w q (-τ) = - netDensity w q τ := by
  obtain ⟨_, hd, _⟩ := h
  unfold netDensity
  have hq' : ∀ s, ((q s : ℚ) : ℝ) = - ((q (w.conj s) : ℚ) : ℝ) := by
    intro s
    have h1 := hq (w.conj s)
    rw [w.conj_invol] at h1
    rw [h1, Rat.cast_neg]
  calc ∑ s : Fin w.n, ((q s : ℚ) : ℝ) * w.density s (-τ)
      = ∑ t : Fin w.n, -(((q t : ℚ) : ℝ) * w.density t τ) := by
        apply Fintype.sum_bijective w.conj (Function.Involutive.bijective w.conj_invol)
        intro s
        rw [hd s τ, hq' s]
        ring
    _ = - ∑ t : Fin w.n, ((q t : ℚ) : ℝ) * w.density t τ := by
        rw [Finset.sum_neg_distrib]

lemma comoving_neg (w : World) (h : Hypothesis w) (q : Fin w.n → ℚ)
    (hq : ∀ s, q (w.conj s) = - q s) (τ : ℝ) :
    comovingCharge w q (-τ) = - comovingCharge w q τ := by
  have hn := netDensity_neg w h q hq τ
  obtain ⟨ha, _, _⟩ := h
  unfold comovingCharge
  rw [ha τ, abs_neg, hn]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h q hq hcons τ hτ
  obtain ⟨C, hC⟩ := hcons
  have h1 := hC 1 one_ne_zero
  have h2 := hC (-1) (by norm_num)
  have hodd := comoving_neg w h q hq 1
  have hC0 : C = 0 := by linarith
  have hτC := hC τ hτ.ne'
  rw [hC0] at hτC
  unfold comovingCharge at hτC
  have ha : 0 < |w.a τ| ^ 3 := pow_pos (abs_pos.mpr (w.a_pos τ hτ).ne') 3
  exact (mul_eq_zero.mp hτC).resolve_left ha.ne'

def swap2 (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

def wN : World where
  n := 2
  conj := swap2
  conj_invol := by decide
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun s => if s = 0 then 1 else -1
  helicity_conj := by decide
  baryon := fun _ => 0
  baryon_conj := fun _ => by simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => if τ = 0 then 0 else 1
  a_bang := by simp
  a_pos := fun τ h => by simp [h.ne']
  density := fun s _ => if s = 0 then 1 else 0
  density_nonneg := fun s _ => by by_cases h : s = 0 <;> simp [h]
  entropy := fun _ => 0
  second_law := monotoneOn_const

def qN : Fin wN.n → ℚ := fun s => ((wN.helicity s : ℤ) : ℚ)

lemma qN_odd : ∀ s, qN (wN.conj s) = - qN s := by
  intro s
  show ((wN.helicity (wN.conj s) : ℤ) : ℚ) = - ((wN.helicity s : ℤ) : ℚ)
  rw [wN.helicity_conj, Int.cast_neg]

lemma qN_val (τ : ℝ) : netDensity wN qN τ = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  show ∑ s : Fin 2, ((((if s = 0 then (1 : ℤ) else -1 : ℤ) : ℚ) : ℝ)) *
      (if s = 0 then (1 : ℝ) else 0) = 1
  rw [Fin.sum_univ_two]
  simp [h10]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wN, ?_⟩
  intro hR
  have hconst : ∀ τ : ℝ, τ ≠ 0 → comovingCharge wN qN τ = 1 := by
    intro τ hτ
    have ha : wN.a τ = 1 := by
      show (if τ = 0 then (0 : ℝ) else 1) = 1
      rw [if_neg hτ]
    unfold comovingCharge
    rw [ha, qN_val τ]
    norm_num
  have h0 := hR qN qN_odd ⟨1, hconst⟩ 1 one_pos
  rw [qN_val 1] at h0
  norm_num at h0
