-- @@ Hyp
/-- Composition of bulk quark matter, per baryon, including electrons: `yu`, `yd`, `ys` are
up, down and strange quarks per baryon and `ye` is electrons per baryon. Bulk matter must be
electrically neutral. Quark charge per baryon is `(2 yu - yd - ys)/3`, so `ye` electrons
cancel it. Any composition of this kind has `ys ≤ 2`. -/
def Neutral (yu yd ys ye : ℝ) : Prop :=
  0 ≤ yu ∧ 0 ≤ yd ∧ 0 ≤ ys ∧ 0 ≤ ye ∧ yu + yd + ys = 3 ∧ 2 * yu - yd - ys = 3 * ye

lemma Neutral.ys_le_two {yu yd ys ye : ℝ} (h : Neutral yu yd ys ye) : ys ≤ 2 := by
  obtain ⟨_, h2, _, h4, h5, h6⟩ := h
  linarith

/-- A neutral atom `(Z, A)` has the flavour content `yu = (A+Z)/A`, `yd = (2A-Z)/A`, `ys = 0`,
`ye = Z/A`. This is a neutral composition. Strong interactions conserve flavour, so it is the
only quark matter an atom could turn into without weak interactions. -/
lemma atom_neutral (Z A : ℕ) (hA : 0 < A) (hZ : Z ≤ A) :
    Neutral (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A) := by
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hZ' : (Z:ℝ) ≤ A := by exact_mod_cast hZ
  have hne : (A:ℝ) ≠ 0 := ne_of_gt hA'
  refine ⟨by positivity, div_nonneg (by linarith) hA'.le, le_refl _, by positivity, ?_, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring

/-- The physical setting. All energies are energy per baryon (MeV) at zero pressure, and
quark matter is taken in the bulk limit (A → ∞, no surface or Coulomb terms).
* `bound Z A`: the nucleus `(Z, A)` exists. `nucE Z A` is its energy per baryon as a neutral
  atom.
* `quarkE yu yd ys ye`: energy per baryon of bulk deconfined quark matter with that
  composition. It is continuous, so it cannot jump just because a trace of strangeness is
  added.
The fields hold only established facts and standard background assumptions:
* ⁵⁶Fe is the lowest-energy nucleus.
* Neutral two-flavour (u,d) quark matter is above iron (Bodmer–Witten background premise).
* No atom is unstable to flavour-preserving (strong-interaction) deconfinement.
No assumption is made about neutral matter that contains strange quarks. -/
structure World : Type where
  nucE : ℕ → ℕ → ℝ
  nucE_pos : ∀ Z A, 0 < nucE Z A
  bound : ℕ → ℕ → Prop
  fe_bound : bound 26 56
  bound_valid : ∀ Z A, bound Z A → 0 < A ∧ Z ≤ A
  fe_min : ∀ Z A, bound Z A → nucE 26 56 ≤ nucE Z A
  quarkE : ℝ → ℝ → ℝ → ℝ → ℝ
  quarkE_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => quarkE p.1 p.2.1 p.2.2.1 p.2.2.2)
  quarkE_pos : ∀ yu yd ys ye, Neutral yu yd ys ye → 0 < quarkE yu yd ys ye
  ud_unstable : ∀ yu yd ye, Neutral yu yd 0 ye → nucE 26 56 < quarkE yu yd 0 ye
  atom_stable : ∀ Z A, bound Z A →
    nucE Z A < quarkE (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A)

/-- Bodmer–Witten hypothesis. The equilibrium ground state of neutral bulk quark matter is the
energy-minimising neutral composition, which is β-equilibrium. It lies strictly below ⁵⁶Fe,
so it is the true ground state of baryonic matter. -/
def Hypothesis (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧
    (∀ a b c d, Neutral a b c d → w.quarkE yu yd ys ye ≤ w.quarkE a b c d) ∧
    w.quarkE yu yd ys ye < w.nucE 26 56

/-- Consequence: the ground state contains strange quarks and lies strictly below every
nucleus. Every atom is still stable against strong (flavour-preserving) conversion. Reaching
the ground state therefore needs weak flavour changes, so every nucleus is only metastable. -/
theorem metastable (w : World) (h : Hypothesis w) :
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
      (∀ Z A, w.bound Z A → w.quarkE yu yd ys ye < w.nucE Z A) ∧
      (∀ Z A, w.bound Z A →
        w.nucE Z A < w.quarkE (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A)) := by
  obtain ⟨yu, yd, ys, ye, hn, _, hlt⟩ := h
  refine ⟨yu, yd, ys, ye, hn, ?_, fun Z A hb => lt_of_lt_of_le hlt (w.fe_min Z A hb),
    fun Z A hb => w.atom_stable Z A hb⟩
  by_contra hc
  have hys : ys = 0 := le_antisymm (not_lt.mp hc) hn.2.2.1
  subst hys
  exact absurd hlt (not_lt.mpr (w.ud_unstable _ _ _ hn).le)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ nucE := fun _ _ => 930
            nucE_pos := fun _ _ => by norm_num
            bound := fun Z A => 0 < A ∧ Z ≤ A
            fe_bound := ⟨by norm_num, by norm_num⟩
            bound_valid := fun _ _ h => h
            fe_min := fun _ _ _ => le_refl _
            quarkE := fun _ _ ys _ => 940 - 30 * ys
            quarkE_cont := by
              show Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (940:ℝ) - 30 * p.2.2.1)
              fun_prop
            quarkE_pos := fun _ _ ys _ h => by
              have := h.ys_le_two
              show (0:ℝ) < 940 - 30 * ys
              linarith
            ud_unstable := fun _ _ _ _ => by
              show (930:ℝ) < 940 - 30 * 0
              norm_num
            atom_stable := fun _ _ _ => by
              show (930:ℝ) < 940 - 30 * 0
              norm_num }, ?_⟩
  refine ⟨1, 0, 2, 0,
    ⟨by norm_num, le_refl _, by norm_num, le_refl _, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b c d hn
    have := hn.ys_le_two
    show (940:ℝ) - 30 * 2 ≤ 940 - 30 * c
    linarith
  · show (940:ℝ) - 30 * 2 < 930
    norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ nucE := fun _ _ => 930
            nucE_pos := fun _ _ => by norm_num
            bound := fun Z A => 0 < A ∧ Z ≤ A
            fe_bound := ⟨by norm_num, by norm_num⟩
            bound_valid := fun _ _ h => h
            fe_min := fun _ _ _ => le_refl _
            quarkE := fun _ _ _ _ => 940
            quarkE_cont := by
              show Continuous (fun _ : ℝ × ℝ × ℝ × ℝ => (940:ℝ))
              exact continuous_const
            quarkE_pos := fun _ _ _ _ _ => by
              show (0:ℝ) < 940
              norm_num
            ud_unstable := fun _ _ _ _ => by
              show (930:ℝ) < 940
              norm_num
            atom_stable := fun _ _ _ => by
              show (930:ℝ) < 940
              norm_num }, ?_⟩
  rintro ⟨_, _, _, _, _, _, hlt⟩
  change (940:ℝ) < 930 at hlt
  norm_num at hlt

-- @@ Stmt
/-- Per-baryon flavour mixing: fraction `1 - t` of composition `a`, fraction `t` of `b`. -/
def mix (t a b : ℝ) : ℝ := (1 - t) * a + t * b

def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    ∀ Z A, w.bound Z A → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      Neutral (mix t (((A:ℝ) + Z) / A) yu) (mix t ((2 * (A:ℝ) - Z) / A) yd)
        (mix t 0 ys) (mix t ((Z:ℝ) / A) ye) ∧
      0 < mix t 0 ys ∧
      w.quarkE (mix t (((A:ℝ) + Z) / A) yu) (mix t ((2 * (A:ℝ) - Z) / A) yd)
        (mix t 0 ys) (mix t ((Z:ℝ) / A) ye) = w.nucE Z A

-- @@ Proof
lemma neutral_mix {a1 a2 a3 a4 b1 b2 b3 b4 t : ℝ} (ha : Neutral a1 a2 a3 a4)
    (hb : Neutral b1 b2 b3 b4) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Neutral (mix t a1 b1) (mix t a2 b2) (mix t a3 b3) (mix t a4 b4) := by
  obtain ⟨a1n, a2n, a3n, a4n, a5, a6⟩ := ha
  obtain ⟨b1n, b2n, b3n, b4n, b5, b6⟩ := hb
  have hs : 0 ≤ 1 - t := by linarith
  unfold mix
  refine ⟨add_nonneg (mul_nonneg hs a1n) (mul_nonneg h0 b1n),
    add_nonneg (mul_nonneg hs a2n) (mul_nonneg h0 b2n),
    add_nonneg (mul_nonneg hs a3n) (mul_nonneg h0 b3n),
    add_nonneg (mul_nonneg hs a4n) (mul_nonneg h0 b4n), ?_, ?_⟩
  · linear_combination (1 - t) * a5 + t * b5
  · linear_combination (1 - t) * a6 + t * b6

lemma ivt_mix (w : World) {a1 a2 a3 a4 b1 b2 b3 b4 N : ℝ}
    (h0 : N < w.quarkE a1 a2 a3 a4) (h1 : w.quarkE b1 b2 b3 b4 < N) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      w.quarkE (mix t a1 b1) (mix t a2 b2) (mix t a3 b3) (mix t a4 b4) = N := by
  have hg : Continuous (fun t : ℝ =>
      ((mix t a1 b1, mix t a2 b2, mix t a3 b3, mix t a4 b4) : ℝ × ℝ × ℝ × ℝ)) := by
    unfold mix
    fun_prop
  have hc : Continuous (fun t : ℝ =>
      w.quarkE (mix t a1 b1) (mix t a2 b2) (mix t a3 b3) (mix t a4 b4)) :=
    w.quarkE_cont.comp hg
  have e0 : ∀ x y : ℝ, mix 0 x y = x := by
    intro x y
    unfold mix
    ring
  have e1 : ∀ x y : ℝ, mix 1 x y = y := by
    intro x y
    unfold mix
    ring
  have hmem : N ∈ Set.Icc
      (w.quarkE (mix 1 a1 b1) (mix 1 a2 b2) (mix 1 a3 b3) (mix 1 a4 b4))
      (w.quarkE (mix 0 a1 b1) (mix 0 a2 b2) (mix 0 a3 b3) (mix 0 a4 b4)) := by
    simp only [e0, e1]
    exact ⟨h1.le, h0.le⟩
  have hivt := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ := hivt hmem
  simp only at hft
  refine ⟨t, lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_, hft⟩
  · intro h
    subst h
    simp only [e0] at hft
    linarith
  · intro h
    subst h
    simp only [e1] at hft
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨yu, yd, ys, ye, hn, _, hlt⟩ := h
  have hys : 0 < ys := by
    rcases lt_or_eq_of_le hn.2.2.1 with h | h
    · exact h
    · exfalso
      subst h
      have := w.ud_unstable _ _ _ hn
      linarith
  refine ⟨yu, yd, ys, ye, hn, hys, fun Z A hb => ?_⟩
  obtain ⟨hA, hZ⟩ := w.bound_valid Z A hb
  have hat := atom_neutral Z A hA hZ
  have h0 := w.atom_stable Z A hb
  have h1 : w.quarkE yu yd ys ye < w.nucE Z A := lt_of_lt_of_le hlt (w.fe_min Z A hb)
  obtain ⟨t, ht0, ht1, hft⟩ := ivt_mix w h0 h1
  refine ⟨t, ht0, ht1, neutral_mix hat hn ht0.le ht1.le, ?_, hft⟩
  simp only [mix, mul_zero, zero_add]
  exact mul_pos ht0 hys

def W0 : World :=
  { nucE := fun _ _ => 930
    nucE_pos := fun _ _ => by norm_num
    bound := fun Z A => 0 < A ∧ Z ≤ A
    fe_bound := ⟨by norm_num, by norm_num⟩
    bound_valid := fun _ _ h => h
    fe_min := fun _ _ _ => le_refl _
    quarkE := fun _ _ _ _ => 940
    quarkE_cont := by
      show Continuous (fun _ : ℝ × ℝ × ℝ × ℝ => (940:ℝ))
      exact continuous_const
    quarkE_pos := fun _ _ _ _ _ => by
      show (0:ℝ) < 940
      norm_num
    ud_unstable := fun _ _ _ _ => by
      show (930:ℝ) < 940
      norm_num
    atom_stable := fun _ _ _ => by
      show (930:ℝ) < 940
      norm_num }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W0, ?_⟩
  rintro ⟨_, _, _, _, _, _, h⟩
  obtain ⟨t, _, _, _, _, ht⟩ := h 26 56 W0.fe_bound
  change (940:ℝ) = 930 at ht
  norm_num at ht
