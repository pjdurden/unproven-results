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
/-- Sharp strangeness threshold: a fixed positive strange fraction `δ` is needed for neutral
bulk quark matter to be as bound as ⁵⁶Fe, and at exactly `δ` some neutral composition is
degenerate with iron. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → δ ≤ ys) ∧
    ∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye = w.nucE 26 56

-- @@ Proof
def stab (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1} ∩ {p | 0 ≤ p.2.1} ∩ {p | 0 ≤ p.2.2.1} ∩ {p | 0 ≤ p.2.2.2} ∩
    {p | p.1 + p.2.1 + p.2.2.1 = 3} ∩ {p | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} ∩
    {p | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma mem_stab (w : World) (p : ℝ × ℝ × ℝ × ℝ) :
    p ∈ stab w ↔ Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56 := by
  simp only [stab, Set.mem_inter_iff, Set.mem_setOf_eq, Neutral]
  tauto

lemma stab_closed (w : World) : IsClosed (stab w) := by
  have hq := w.quarkE_cont
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_le hq continuous_const

lemma stab_compact (w : World) : IsCompact (stab w) := by
  have hK : IsCompact (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ
      (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 2))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hK.of_isClosed_subset (stab_closed w) ?_
  intro p hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, _⟩ := (mem_stab w p).1 hp
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨a, b, c, d, hn, _, hlt⟩ := h
  have hne : (stab w).Nonempty := ⟨(a, b, c, d), (mem_stab w _).2 ⟨hn, hlt.le⟩⟩
  obtain ⟨⟨u, v, s, e⟩, hx, hmin⟩ := (stab_compact w).exists_isMinOn hne
    (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) (by fun_prop)
  have hx' : Neutral u v s e ∧ w.quarkE u v s e ≤ w.nucE 26 56 := (mem_stab w _).1 hx
  obtain ⟨hxn, hxle⟩ := hx'
  have hmin' : ∀ yu yd ys ye, Neutral yu yd ys ye →
      w.quarkE yu yd ys ye ≤ w.nucE 26 56 → s ≤ ys :=
    fun yu yd ys ye hn hle => isMinOn_iff.mp hmin (yu, yd, ys, ye) ((mem_stab w _).2 ⟨hn, hle⟩)
  have hs0 : 0 < s := by
    rcases lt_or_eq_of_le hxn.2.2.1 with h | h
    · exact h
    · subst h
      exact absurd hxle (not_le.mpr (w.ud_unstable _ _ _ hxn))
  have heq : w.quarkE u v s e = w.nucE 26 56 := by
    by_contra hne'
    have hlt' : w.quarkE u v s e < w.nucE 26 56 := lt_of_le_of_ne hxle hne'
    have hg : Continuous (fun t : ℝ => w.quarkE u (v + t) (s - t) e) := by
      have := w.quarkE_cont.comp
        (show Continuous (fun t : ℝ => (u, v + t, s - t, e)) by fun_prop)
      exact this
    have hU : IsOpen ((fun t : ℝ => w.quarkE u (v + t) (s - t) e) ⁻¹'
        Set.Iio (w.nucE 26 56)) :=
      isOpen_Iio.preimage hg
    have h0 : (0:ℝ) ∈ (fun t : ℝ => w.quarkE u (v + t) (s - t) e) ⁻¹'
        Set.Iio (w.nucE 26 56) := by
      show w.quarkE u (v + 0) (s - 0) e < w.nucE 26 56
      simpa using hlt'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    have ht0 : 0 < min (ε / 2) s := lt_min (by linarith) hs0
    have hts : min (ε / 2) s ≤ s := min_le_right _ _
    have htε : min (ε / 2) s ≤ ε / 2 := min_le_left _ _
    have hmem : min (ε / 2) s ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith
    have hlt2 : w.quarkE u (v + min (ε / 2) s) (s - min (ε / 2) s) e < w.nucE 26 56 :=
      hball hmem
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hxn
    have hN : Neutral u (v + min (ε / 2) s) (s - min (ε / 2) s) e :=
      ⟨h1, by linarith, by linarith, h4, by linarith, by linarith⟩
    have := hmin' _ _ _ _ hN hlt2.le
    linarith
  exact ⟨s, hs0, hmin', u, v, e, hxn, heq⟩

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
