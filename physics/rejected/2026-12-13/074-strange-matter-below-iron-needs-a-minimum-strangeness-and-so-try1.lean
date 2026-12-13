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
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye ≤ w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → δ ≤ ys) ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE 26 56)

-- @@ Proof
def lowSet (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma lowSet_closed (w : World) : IsClosed (lowSet w) := by
  show IsClosed {p : ℝ × ℝ × ℝ × ℝ |
    (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 = 3 ∧
      2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2) ∧
    w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}
  simp only [Set.setOf_and]
  repeat' apply IsClosed.inter
  all_goals first
    | exact isClosed_le w.quarkE_cont continuous_const
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

lemma lowSet_compact (w : World) : IsCompact (lowSet w) := by
  have hK0 : IsCompact (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ
      (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hK0.of_isClosed_subset (lowSet_closed w) ?_
  rintro ⟨a, b, c, d⟩ hp
  have hp' : Neutral a b c d ∧ w.quarkE a b c d ≤ w.nucE 26 56 := hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := hp'
  exact Set.mk_mem_prod ⟨h1, by linarith⟩ (Set.mk_mem_prod ⟨h2, by linarith⟩
    (Set.mk_mem_prod ⟨h3, by linarith⟩ ⟨h4, by linarith⟩))

lemma strangeness_gap (w : World) (h : Hypothesis w) :
    ∃ δ : ℝ, 0 < δ ∧
      (∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye ≤ w.nucE 26 56) ∧
      (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 →
        δ ≤ ys) := by
  obtain ⟨yu, yd, ys, ye, hn, -, hlt⟩ := h
  have hne : (lowSet w).Nonempty :=
    ⟨(yu, yd, ys, ye), show Neutral yu yd ys ye ∧ w.quarkE yu yd ys ye ≤ w.nucE 26 56 from
      ⟨hn, hlt.le⟩⟩
  obtain ⟨⟨a, b, c, d⟩, hpC, hmin⟩ := (lowSet_compact w).exists_isMinOn hne
    (Continuous.continuousOn (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) (by fun_prop))
  have hp : Neutral a b c d ∧ w.quarkE a b c d ≤ w.nucE 26 56 := hpC
  have hmin' := isMinOn_iff.mp hmin
  have hc : 0 < c := by
    rcases lt_or_eq_of_le hp.1.2.2.1 with hc | hc
    · exact hc
    · exfalso
      subst hc
      have := w.ud_unstable a b d hp.1
      linarith [hp.2]
  refine ⟨c, hc, ⟨a, b, d, hp.1, hp.2⟩, ?_⟩
  intro yu' yd' ys' ye' hn' hle
  exact hmin' (yu', yd', ys', ye')
    (show Neutral yu' yd' ys' ye' ∧ w.quarkE yu' yd' ys' ye' ≤ w.nucE 26 56 from ⟨hn', hle⟩)

lemma iron_degenerate (w : World) (h : Hypothesis w) :
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE 26 56 := by
  obtain ⟨yu, yd, ys, ye, hn, hys, hlow, -⟩ := metastable w h
  have hlt := hlow 26 56 w.fe_bound
  have hn12 : Neutral 1 2 0 0 :=
    ⟨by norm_num, by norm_num, le_refl _, le_refl _, by norm_num, by norm_num⟩
  have hq := w.ud_unstable 1 2 0 hn12
  have hγ : Continuous (fun t : ℝ => (((1 - t) * yu + t, (1 - t) * yd + 2 * t,
      (1 - t) * ys, (1 - t) * ye) : ℝ × ℝ × ℝ × ℝ)) := by fun_prop
  have hf : Continuous (fun t : ℝ => w.quarkE ((1 - t) * yu + t) ((1 - t) * yd + 2 * t)
      ((1 - t) * ys) ((1 - t) * ye)) := w.quarkE_cont.comp hγ
  have e0 : w.quarkE ((1 - 0) * yu + 0) ((1 - 0) * yd + 2 * 0) ((1 - 0) * ys) ((1 - 0) * ye)
      = w.quarkE yu yd ys ye := by norm_num
  have e1 : w.quarkE ((1 - 1) * yu + 1) ((1 - 1) * yd + 2 * 1) ((1 - 1) * ys) ((1 - 1) * ye)
      = w.quarkE 1 2 0 0 := by norm_num
  have hmem : w.nucE 26 56 ∈ Set.Icc
      (w.quarkE ((1 - 0) * yu + 0) ((1 - 0) * yd + 2 * 0) ((1 - 0) * ys) ((1 - 0) * ye))
      (w.quarkE ((1 - 1) * yu + 1) ((1 - 1) * yd + 2 * 1) ((1 - 1) * ys) ((1 - 1) * ye)) := by
    rw [e0, e1]
    exact ⟨hlt.le, hq.le⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ :=
    intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn hmem
  have hft' : w.quarkE ((1 - t) * yu + t) ((1 - t) * yd + 2 * t) ((1 - t) * ys)
      ((1 - t) * ye) = w.nucE 26 56 := hft
  have ht1' : t < 1 := by
    rcases lt_or_eq_of_le ht1 with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hft'
      norm_num at hft'
      linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hs : 0 < (1 - t) * ys := mul_pos (by linarith) hys
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  refine ⟨(1 - t) * yu + t, (1 - t) * yd + 2 * t, (1 - t) * ys, (1 - t) * ye,
    ⟨add_nonneg (mul_nonneg h1t h1) ht0, add_nonneg (mul_nonneg h1t h2) (by linarith),
      mul_nonneg h1t h3, mul_nonneg h1t h4, ?_, ?_⟩, hs, hft'⟩
  · linear_combination (1 - t) * h5
  · linear_combination (1 - t) * h6

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨δ, hδ, hw, hall⟩ := strangeness_gap w h
  exact ⟨δ, hδ, hw, hall, iron_degenerate w h⟩

theorem needs : ∃ w, ¬ Result w := by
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
  rintro ⟨_, _, ⟨_, _, _, _, hle⟩, _, _⟩
  change (940:ℝ) ≤ 930 at hle
  norm_num at hle
