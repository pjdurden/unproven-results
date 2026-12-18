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
/-- Critical strangeness: below strangeness `δ` every neutral quark-matter composition is
above iron, and at strangeness exactly `δ` some neutral composition is degenerate with iron. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < δ → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    ∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye = w.nucE 26 56

-- @@ Proof
def strangeBound (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma strangeBound_closed (w : World) : IsClosed (strangeBound w) := by
  have e : strangeBound w =
      {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2.1} ∩ {p | 0 ≤ p.2.2.1} ∩
      {p | 0 ≤ p.2.2.2} ∩ {p | p.1 + p.2.1 + p.2.2.1 = 3} ∩
      {p | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} ∩
      {p | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56} := by
    ext p
    simp only [strangeBound, Neutral, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) (isClosed_le w.quarkE_cont continuous_const)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)

lemma strangeBound_compact (w : World) : IsCompact (strangeBound w) := by
  have hK : IsCompact (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ
      (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hK.of_isClosed_subset (strangeBound_closed w) ?_
  intro p hp
  have hp' : Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56 := hp
  obtain ⟨⟨ha, hb, hc, hd, hs, hq⟩, _⟩ := hp'
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, ⟨hc, ?_⟩, ⟨hd, ?_⟩⟩ <;> linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨yu, yd, ys, ye, hn, -, hlt⟩
  have hne : (strangeBound w).Nonempty :=
    ⟨(yu, yd, ys, ye), show _ ∧ _ from ⟨hn, hlt.le⟩⟩
  obtain ⟨⟨a, b, δ, e⟩, hp, hmin⟩ := (strangeBound_compact w).exists_isMinOn hne
    (show Continuous (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) by fun_prop).continuousOn
  rw [isMinOn_iff] at hmin
  have hp' : Neutral a b δ e ∧ w.quarkE a b δ e ≤ w.nucE 26 56 := hp
  have hδ : 0 < δ := by
    rcases hp'.1.2.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hp'
      have := w.ud_unstable a b e hp'.1
      linarith [hp'.2]
  refine ⟨δ, hδ, ?_, a, b, e, hp'.1, ?_⟩
  · intro yu' yd' ys' ye' hn' hys
    by_contra hc
    push_neg at hc
    have hmem : (yu', yd', ys', ye') ∈ strangeBound w := show _ ∧ _ from ⟨hn', hc⟩
    have : δ ≤ ys' := hmin _ hmem
    linarith
  · by_contra hne'
    have hlt' : w.quarkE a b δ e < w.nucE 26 56 := lt_of_le_of_ne hp'.2 hne'
    have hcont : Continuous (fun t : ℝ =>
        w.quarkE ((1 - t) * a + t) ((1 - t) * b + 2 * t) ((1 - t) * δ) ((1 - t) * e)) := by
      have hg : Continuous (fun t : ℝ =>
          ((1 - t) * a + t, (1 - t) * b + 2 * t, (1 - t) * δ, (1 - t) * e)) := by
        fun_prop
      exact w.quarkE_cont.comp hg
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (w.nucE 26 56 - w.quarkE a b δ e) (by linarith)
    obtain ⟨t, ht0, ht1, htη⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t < η :=
      ⟨min (η / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
        lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hdist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htη
    have h1 := hball hdist
    have h2 : w.quarkE ((1 - t) * a + t) ((1 - t) * b + 2 * t) ((1 - t) * δ) ((1 - t) * e)
        < w.nucE 26 56 := by
      rw [Real.dist_eq] at h1
      have h3 := (abs_lt.mp h1).2
      simp only [sub_zero, one_mul, mul_zero, add_zero] at h3
      linarith
    have hnt : Neutral ((1 - t) * a + t) ((1 - t) * b + 2 * t) ((1 - t) * δ) ((1 - t) * e) := by
      obtain ⟨ha, hb, hc, hd', hs, hq⟩ := hp'.1
      have h1t : 0 ≤ 1 - t := by linarith
      refine ⟨?_, ?_, mul_nonneg h1t hc, mul_nonneg h1t hd', ?_, ?_⟩
      · have := mul_nonneg h1t ha
        linarith
      · have := mul_nonneg h1t hb
        linarith
      · linear_combination (1 - t) * hs
      · linear_combination (1 - t) * hq
    have hmem : ((1 - t) * a + t, (1 - t) * b + 2 * t, (1 - t) * δ, (1 - t) * e)
        ∈ strangeBound w := show _ ∧ _ from ⟨hnt, h2.le⟩
    have : δ ≤ (1 - t) * δ := hmin _ hmem
    nlinarith [mul_pos ht0 hδ]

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
  rintro ⟨δ, _, _, yu, yd, ye, _, heq⟩
  change (940:ℝ) = 930 at heq
  norm_num at heq
