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
/-- Consequences of the CPT mirror at the Bang:
* every even-order conformal-time derivative of the scale factor vanishes at τ = 0;
* every odd-order derivative of the total entropy vanishes at τ = 0;
* the Bang is a global entropy minimum over the whole history;
* before the Bang entropy decreases toward the Bang (reversed arrow of time). -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, iteratedDeriv (2 * k) w.a 0 = 0) ∧
  (∀ k : ℕ, iteratedDeriv (2 * k + 1) w.entropy 0 = 0) ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)

-- @@ Proof
/-- odd about τ = 0 -/
def IsOddFn (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = - f x

/-- even about τ = 0 -/
def IsEvenFn (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x

lemma deriv_reflect (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => f (-y)) x = - deriv f (-x) := by
  by_cases h : DifferentiableAt ℝ f (-x)
  · have h1 := h.hasDerivAt.comp x (hasDerivAt_neg x)
    have h1' : HasDerivAt (fun y => f (-y)) (deriv f (-x) * (-1)) x := h1
    rw [h1'.deriv]
    ring
  · have h2 : ¬ DifferentiableAt ℝ (fun y => f (-y)) x := by
      intro hd
      have hd' : DifferentiableAt ℝ (fun y => f (-y)) (-(-x)) := by rwa [neg_neg]
      have hc := hd'.comp (-x) (hasDerivAt_neg (-x)).differentiableAt
      have hc2 : DifferentiableAt ℝ f (-x) := by
        convert hc using 1
        funext z
        simp
      exact h hc2
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h2, neg_zero]

lemma deriv_even_of_odd {g : ℝ → ℝ} (hg : IsOddFn g) : IsEvenFn (deriv g) := by
  intro x
  have hfun : (fun y => g (-y)) = -g := funext fun y => hg y
  have h1 := deriv_reflect g (-x)
  rw [hfun, deriv.neg, neg_neg] at h1
  linarith

lemma deriv_odd_of_even {g : ℝ → ℝ} (hg : IsEvenFn g) : IsOddFn (deriv g) := by
  intro x
  have hfun : (fun y => g (-y)) = g := funext fun y => hg y
  have h1 := deriv_reflect g x
  rw [hfun] at h1
  linarith

lemma odd_zero {g : ℝ → ℝ} (hg : IsOddFn g) : g 0 = 0 := by
  have h := hg 0
  rw [neg_zero] at h
  linarith

lemma iter_odd (f : ℝ → ℝ) (hf : IsOddFn f) :
    ∀ k : ℕ, IsOddFn (iteratedDeriv (2 * k) f) ∧ IsEvenFn (iteratedDeriv (2 * k + 1) f) := by
  intro k
  induction k with
  | zero =>
    have h0 : iteratedDeriv (2 * 0) f = f := by simp
    have h1 : iteratedDeriv (2 * 0 + 1) f = deriv f := by simp
    rw [h0, h1]
    exact ⟨hf, deriv_even_of_odd hf⟩
  | succ k ih =>
    have e1 : iteratedDeriv (2 * (k + 1)) f = deriv (iteratedDeriv (2 * k + 1) f) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      exact iteratedDeriv_succ
    have e2 : iteratedDeriv (2 * (k + 1) + 1) f = deriv (iteratedDeriv (2 * (k + 1)) f) :=
      iteratedDeriv_succ
    have hodd : IsOddFn (iteratedDeriv (2 * (k + 1)) f) := by
      rw [e1]
      exact deriv_odd_of_even ih.2
    refine ⟨hodd, ?_⟩
    rw [e2]
    exact deriv_even_of_odd hodd

lemma iter_even (f : ℝ → ℝ) (hf : IsEvenFn f) :
    ∀ k : ℕ, IsEvenFn (iteratedDeriv (2 * k) f) ∧ IsOddFn (iteratedDeriv (2 * k + 1) f) := by
  intro k
  induction k with
  | zero =>
    have h0 : iteratedDeriv (2 * 0) f = f := by simp
    have h1 : iteratedDeriv (2 * 0 + 1) f = deriv f := by simp
    rw [h0, h1]
    exact ⟨hf, deriv_odd_of_even hf⟩
  | succ k ih =>
    have e1 : iteratedDeriv (2 * (k + 1)) f = deriv (iteratedDeriv (2 * k + 1) f) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      exact iteratedDeriv_succ
    have e2 : iteratedDeriv (2 * (k + 1) + 1) f = deriv (iteratedDeriv (2 * (k + 1)) f) :=
      iteratedDeriv_succ
    have hev : IsEvenFn (iteratedDeriv (2 * (k + 1)) f) := by
      rw [e1]
      exact deriv_even_of_odd ih.2
    refine ⟨hev, ?_⟩
    rw [e2]
    exact deriv_odd_of_even hev

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨ha, -, hs⟩
  have haodd : IsOddFn w.a := ha
  have hseven : IsEvenFn w.entropy := hs
  have hmin : ∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ := by
    intro τ
    rcases le_total 0 τ with h | h
    · exact w.second_law (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr h) h
    · rw [← hs τ]
      exact w.second_law (Set.mem_Ici.mpr (le_refl (0:ℝ)))
        (Set.mem_Ici.mpr (neg_nonneg.mpr h)) (neg_nonneg.mpr h)
  refine ⟨fun k => odd_zero (iter_odd w.a haodd k).1,
          fun k => odd_zero (iter_even w.entropy hseven k).2, hmin, ?_⟩
  intro x hx y hy hxy
  have hy0 : y ≤ 0 := Set.mem_Iic.mp hy
  have hx0 : x ≤ 0 := le_trans hxy hy0
  rw [← hs x, ← hs y]
  exact w.second_law (Set.mem_Ici.mpr (neg_nonneg.mpr hy0))
    (Set.mem_Ici.mpr (neg_nonneg.mpr hx0)) (neg_le_neg hxy)

/-- A world obeying the second law on our side whose entropy keeps rising through the Bang. -/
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
    intro a _ b _ h
    exact h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wArrow, ?_⟩
  intro h
  have h1 : wArrow.entropy 0 ≤ wArrow.entropy (-1) := h.2.2.1 (-1)
  have h2 : wArrow.entropy 0 = 0 := rfl
  have h3 : wArrow.entropy (-1) = -1 := rfl
  rw [h2, h3] at h1
  norm_num at h1
