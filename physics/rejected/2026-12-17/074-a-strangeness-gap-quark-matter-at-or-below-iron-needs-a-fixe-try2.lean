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
/-- Strangeness gap: some neutral bulk quark matter lies below every nucleus, and there is a
fixed `δ > 0` such that every neutral composition at or below ⁵⁶Fe has at least `δ` strange
quarks per baryon. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ ∀ Z A, w.bound Z A → w.quarkE yu yd ys ye < w.nucE Z A) ∧
    ∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → δ ≤ ys

-- @@ Proof
def stableSet (w : World) (E : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1} ∩
    {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.1} ∩ {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.2} ∩
    {p : ℝ × ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2.1 = 3} ∩
    {p : ℝ × ℝ × ℝ × ℝ | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} ∩
    {p : ℝ × ℝ × ℝ × ℝ | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ E}

lemma mem_stableSet {w : World} {E a b c d : ℝ} :
    (a, b, c, d) ∈ stableSet w E ↔ Neutral a b c d ∧ w.quarkE a b c d ≤ E := by
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

lemma stableSet_compact (w : World) (E : ℝ) : IsCompact (stableSet w E) := by
  have hbox : IsCompact ((Set.Icc (0:ℝ) 3) ×ˢ ((Set.Icc (0:ℝ) 3) ×ˢ
      ((Set.Icc (0:ℝ) 3) ×ˢ (Set.Icc (0:ℝ) 3)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hbox.of_isClosed_subset ?_ ?_
  · have hq := w.quarkE_cont
    unfold stableSet
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
      (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le hq continuous_const
  · rintro ⟨a, b, c, d⟩ hp
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, _⟩ := mem_stableSet.mp hp
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩, ⟨h4, ?_⟩⟩ <;> linarith

def flatWorld : World :=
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

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨yu, yd, ys, ye, hn, _, hlt⟩ := h
  have hne : (stableSet w (w.nucE 26 56)).Nonempty :=
    ⟨(yu, yd, ys, ye), mem_stableSet.mpr ⟨hn, hlt.le⟩⟩
  obtain ⟨⟨a, b, c, d⟩, hq, hmin⟩ := (stableSet_compact w (w.nucE 26 56)).exists_isMinOn hne
    (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1)).continuousOn
  obtain ⟨hqn, hqE⟩ := mem_stableSet.mp hq
  have hpos : 0 < c := by
    rcases hqn.2.2.1.lt_or_eq with h0 | h0
    · exact h0
    · subst h0
      exact absurd hqE (not_le.mpr (w.ud_unstable _ _ _ hqn))
  refine ⟨c, hpos, ⟨yu, yd, ys, ye, hn, fun Z A hb => lt_of_lt_of_le hlt (w.fe_min Z A hb)⟩, ?_⟩
  intro a' b' c' d' hn' hE'
  exact isMinOn_iff.mp hmin _ (mem_stableSet.mpr ⟨hn', hE'⟩)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨flatWorld, ?_⟩
  rintro ⟨_, _, ⟨_, _, _, _, _, hlt⟩, _⟩
  have h := hlt 26 56 flatWorld.fe_bound
  change (940:ℝ) < 930 at h
  norm_num at h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨_, _, ⟨yu, yd, ys, ye, hn, hlt⟩, _⟩
  have hne : (stableSet w (w.quarkE yu yd ys ye)).Nonempty :=
    ⟨(yu, yd, ys, ye), mem_stableSet.mpr ⟨hn, le_rfl⟩⟩
  obtain ⟨⟨a, b, c, d⟩, hq, hmin⟩ :=
    (stableSet_compact w _).exists_isMinOn hne w.quarkE_cont.continuousOn
  obtain ⟨hqn, hqE⟩ := mem_stableSet.mp hq
  refine ⟨a, b, c, d, hqn, ?_, lt_of_le_of_lt hqE (hlt 26 56 w.fe_bound)⟩
  intro a' b' c' d' hn'
  by_cases hle : w.quarkE a' b' c' d' ≤ w.quarkE yu yd ys ye
  · exact isMinOn_iff.mp hmin _ (mem_stableSet.mpr ⟨hn', hle⟩)
  · exact hqE.trans (not_le.mp hle).le
