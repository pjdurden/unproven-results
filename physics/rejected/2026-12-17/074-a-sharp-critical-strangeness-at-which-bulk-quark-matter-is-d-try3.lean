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
/-- Critical strangeness: there is `s*` in `(0, 2]` such that neutral bulk quark matter with
fewer than `s*` strange quarks per baryon lies strictly above ⁵⁶Fe, some neutral composition
with exactly `s*` is exactly degenerate with ⁵⁶Fe, and every neutral composition strictly below
⁵⁶Fe has strangeness strictly above `s*`. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s ≤ 2 ∧
    (∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye = w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < s → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye < w.nucE 26 56 → s < ys)

-- @@ Proof
def lowSet (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma mem_lowSet (w : World) (p : ℝ × ℝ × ℝ × ℝ) :
    p ∈ lowSet w ↔ (Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56) := Iff.rfl

lemma lowSet_closed (w : World) : IsClosed (lowSet w) := by
  show IsClosed (({p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2.1} ∩ ({p | 0 ≤ p.2.2.1} ∩
      ({p | 0 ≤ p.2.2.2} ∩ ({p | p.1 + p.2.1 + p.2.2.1 = 3} ∩
      {p | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2}))))) ∩
      {p | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56})
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))) ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_le w.quarkE_cont continuous_const

lemma lowSet_compact (w : World) : IsCompact (lowSet w) := by
  have hsub : lowSet w ⊆ (Set.Icc (0:ℝ) 3) ×ˢ ((Set.Icc (0:ℝ) 3) ×ˢ
      ((Set.Icc (0:ℝ) 3) ×ˢ (Set.Icc (0:ℝ) 3))) := by
    intro p hp
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, _⟩ := (mem_lowSet w p).1 hp
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩
  exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset
    (lowSet_closed w) hsub

/-- Descent: any neutral state strictly below iron can be moved, along a neutral segment toward
two-flavour matter, to a state exactly degenerate with iron and with strictly less strangeness. -/
lemma descend (w : World) {yu yd ys ye : ℝ} (hn : Neutral yu yd ys ye)
    (hlt : w.quarkE yu yd ys ye < w.nucE 26 56) :
    ∃ a b c d, Neutral a b c d ∧ w.quarkE a b c d = w.nucE 26 56 ∧ c < ys := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have hys : 0 < ys := by
    rcases lt_or_eq_of_le h3 with h | h
    · exact h
    · exfalso
      subst h
      have := w.ud_unstable yu yd ye ⟨h1, h2, le_refl _, h4, h5, h6⟩
      linarith
  have hp0 : Neutral 1 2 0 0 :=
    ⟨by norm_num, by norm_num, le_refl _, le_refl _, by norm_num, by norm_num⟩
  have hu := w.ud_unstable 1 2 0 hp0
  set f : ℝ → ℝ := fun t => w.quarkE ((1 - t) * yu + t * 1) ((1 - t) * yd + t * 2)
    ((1 - t) * ys) ((1 - t) * ye) with hf
  have hfc : Continuous f := by
    have hg : Continuous (fun t : ℝ => (((1 - t) * yu + t * 1), (((1 - t) * yd + t * 2),
        (((1 - t) * ys), ((1 - t) * ye))))) := by fun_prop
    rw [hf]
    exact w.quarkE_cont.comp hg
  have h0 : f 0 = w.quarkE yu yd ys ye := by simp [hf]
  have h1' : f 1 = w.quarkE 1 2 0 0 := by simp [hf]
  have hmem : w.nucE 26 56 ∈ Set.Icc (f 0) (f 1) :=
    Set.mem_Icc.mpr ⟨by rw [h0]; exact hlt.le, by rw [h1']; exact hu.le⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ :=
    intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hfc.continuousOn hmem
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · subst h
      rw [h0] at hft
      linarith
  refine ⟨(1 - t) * yu + t * 1, (1 - t) * yd + t * 2, (1 - t) * ys, (1 - t) * ye,
    ⟨add_nonneg (mul_nonneg (by linarith) h1) (by linarith),
     add_nonneg (mul_nonneg (by linarith) h2) (by linarith),
     mul_nonneg (by linarith) h3, mul_nonneg (by linarith) h4,
     by linear_combination (1 - t) * h5, by linear_combination (1 - t) * h6⟩, hft, ?_⟩
  nlinarith [mul_pos htpos hys]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨gu, gd, gs, ge, hg, _, hglt⟩ := h
  have hne : (lowSet w).Nonempty := ⟨(gu, gd, gs, ge), (mem_lowSet w _).2 ⟨hg, hglt.le⟩⟩
  obtain ⟨m, hmK, hmin⟩ := (lowSet_compact w).exists_isMinOn hne
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1).continuousOn
  have hmin' : ∀ q ∈ lowSet w, m.2.2.1 ≤ q.2.2.1 := isMinOn_iff.mp hmin
  obtain ⟨hm, hmE⟩ := (mem_lowSet w m).1 hmK
  have key : ∀ a b c d, Neutral a b c d → w.quarkE a b c d < w.nucE 26 56 → m.2.2.1 < c := by
    intro a b c d hn hlt
    obtain ⟨a', b', c', d', hn', heq, hlt'⟩ := descend w hn hlt
    have := hmin' (a', b', c', d') ((mem_lowSet w _).2 ⟨hn', heq.le⟩)
    exact lt_of_le_of_lt this hlt'
  have hspos : 0 < m.2.2.1 := by
    rcases lt_or_eq_of_le hm.2.2.1 with h | h
    · exact h
    · exfalso
      have hm0 : Neutral m.1 m.2.1 0 m.2.2.2 := by rw [h]; exact hm
      have := w.ud_unstable m.1 m.2.1 m.2.2.2 hm0
      rw [← h] at hmE
      linarith
  have hdeg : w.quarkE m.1 m.2.1 m.2.2.1 m.2.2.2 = w.nucE 26 56 := by
    rcases lt_or_eq_of_le hmE with h | h
    · exact absurd (key _ _ _ _ hm h) (lt_irrefl _)
    · exact h
  refine ⟨m.2.2.1, hspos, hm.ys_le_two, ⟨m.1, m.2.1, m.2.2.2, hm, hdeg⟩, ?_, key⟩
  intro a b c d hn hlt
  by_contra hle
  push_neg at hle
  have := hmin' (a, b, c, d) ((mem_lowSet w _).2 ⟨hn, hle⟩)
  exact absurd hlt (not_lt.mpr this)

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
  rintro ⟨s, _, _, ⟨yu, yd, ye, _, heq⟩, _, _⟩
  change (940:ℝ) = 930 at heq
  norm_num at heq
