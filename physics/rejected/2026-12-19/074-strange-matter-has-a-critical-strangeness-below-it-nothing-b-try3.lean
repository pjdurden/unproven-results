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
/-- Critical strangeness: there is `s > 0` such that every neutral bulk quark composition
with strangeness per baryon below `s` lies strictly above ⁵⁶Fe, and some neutral composition
with strangeness exactly `s` is exactly degenerate with ⁵⁶Fe. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < s → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    ∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye = w.nucE 26 56

-- @@ Proof
lemma isClosed_neutral :
    IsClosed {p : ℝ × ℝ × ℝ × ℝ | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have e : {p : ℝ × ℝ × ℝ × ℝ | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2} =
      {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1} ∩
        ({p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.1} ∩ ({p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.2} ∩
        ({p : ℝ × ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2.1 = 3} ∩
          {p : ℝ × ℝ × ℝ × ℝ | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2})))) :=
    Set.ext fun _ => Iff.rfl
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) (by fun_prop)

lemma isCompact_box :
    IsCompact (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3))) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

lemma neutral_subset_box :
    {p : ℝ × ℝ × ℝ × ℝ | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2} ⊆
      Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3)) := by
  intro p hp
  have hp' : Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp'
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩

lemma isCompact_below (w : World) (E : ℝ) :
    IsCompact ({p : ℝ × ℝ × ℝ × ℝ | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2} ∩
      {p : ℝ × ℝ × ℝ × ℝ | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ E}) :=
  IsCompact.of_isClosed_subset isCompact_box
    (IsClosed.inter isClosed_neutral (isClosed_le w.quarkE_cont continuous_const))
    (fun _ hp => neutral_subset_box hp.1)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨yu0, yd0, ys0, ye0, hn0, -, hlt0⟩ := h
  have hK := isCompact_below w (w.nucE 26 56)
  have hne : ({p : ℝ × ℝ × ℝ × ℝ | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2} ∩
      {p : ℝ × ℝ × ℝ × ℝ | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}).Nonempty :=
    ⟨(yu0, yd0, ys0, ye0), ⟨hn0, hlt0.le⟩⟩
  obtain ⟨⟨a, b, c, d⟩, ⟨hn, hle⟩, hmin⟩ := hK.exists_isMinOn hne
    (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1)).continuousOn
  have hn' : Neutral a b c d := hn
  have hle' : w.quarkE a b c d ≤ w.nucE 26 56 := hle
  have hmin' := isMinOn_iff.mp hmin
  have hc : 0 < c := by
    rcases lt_or_eq_of_le hn'.2.2.1 with h | h
    · exact h
    · subst h
      exact absurd hle' (not_le.mpr (w.ud_unstable a b d hn'))
  refine ⟨c, hc, ?_, ?_⟩
  · intro y1 y2 y3 y4 hy hlt
    by_contra hcon
    have hcon' : w.quarkE y1 y2 y3 y4 ≤ w.nucE 26 56 := not_lt.mp hcon
    have h' : c ≤ y3 := hmin' (y1, y2, y3, y4) ⟨hy, hcon'⟩
    linarith
  · have hγ : Continuous (fun t : ℝ =>
        ((1 - t) * a + t, (1 - t) * b + 2 * t, (1 - t) * c, (1 - t) * d)) := by fun_prop
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t =>
        w.quarkE ((1 - t) * a + t) ((1 - t) * b + 2 * t) ((1 - t) * c) ((1 - t) * d) :=
      ⟨_, rfl⟩
    have hgc : Continuous g := by
      rw [hg]
      exact w.quarkE_cont.comp hγ
    have hg0 : g 0 = w.quarkE a b c d := by
      rw [hg]
      norm_num
    have hg1 : g 1 = w.quarkE 1 2 0 0 := by
      rw [hg]
      norm_num
    have hz : Neutral 1 2 0 0 :=
      ⟨by norm_num, by norm_num, le_refl _, le_refl _, by norm_num, by norm_num⟩
    have hmem : w.nucE 26 56 ∈ Set.Icc (g 0) (g 1) :=
      ⟨by rw [hg0]; exact hle', by rw [hg1]; exact (w.ud_unstable 1 2 0 hz).le⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hgt⟩ :=
      intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hgc.continuousOn hmem
    have hq : w.quarkE ((1 - t) * a + t) ((1 - t) * b + 2 * t) ((1 - t) * c) ((1 - t) * d)
        = w.nucE 26 56 := by
      rw [hg] at hgt
      exact hgt
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn'
    have ht1' : 0 ≤ 1 - t := by linarith
    have hnt : Neutral ((1 - t) * a + t) ((1 - t) * b + 2 * t) ((1 - t) * c) ((1 - t) * d) :=
      ⟨add_nonneg (mul_nonneg ht1' n1) ht0, add_nonneg (mul_nonneg ht1' n2) (by linarith),
        mul_nonneg ht1' n3, mul_nonneg ht1' n4,
        by linear_combination (1 - t) * n5, by linear_combination (1 - t) * n6⟩
    have hle2 : c ≤ (1 - t) * c :=
      hmin' ((1 - t) * a + t, (1 - t) * b + 2 * t, (1 - t) * c, (1 - t) * d) ⟨hnt, hq.le⟩
    have ht : t = 0 := by
      by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
      nlinarith [mul_pos htpos hc]
    have hcs : (1 - t) * c = c := by
      rw [ht]
      ring
    refine ⟨(1 - t) * a + t, (1 - t) * b + 2 * t, (1 - t) * d, ?_, ?_⟩
    · rw [← hcs]
      exact hnt
    · rw [← hcs]
      exact hq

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
  rintro ⟨s, _, _, yu, yd, ye, _, heq⟩
  change (940:ℝ) = 930 at heq
  norm_num at heq
