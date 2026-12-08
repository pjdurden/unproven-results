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
/-- There is a strictly positive minimum strangeness per baryon `ε` for neutral bulk quark
matter at least as bound as ⁵⁶Fe: some such composition has exactly `ε`, and every such
composition has at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∃ yu yd ye, Neutral yu yd ε ye ∧ w.quarkE yu yd ε ye ≤ w.nucE 26 56) ∧
    ∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → ε ≤ ys

-- @@ Proof
/-- Neutral quark-matter compositions bound at least as tightly as iron. -/
def lowSet (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma mem_lowSet {w : World} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ lowSet w ↔ (Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56) := Iff.rfl

lemma isClosed_lowSet (w : World) : IsClosed (lowSet w) := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | (0:ℝ) ≤ p.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | (0:ℝ) ≤ p.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | (0:ℝ) ≤ p.2.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | (0:ℝ) ≤ p.2.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h5 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2.1 = 3} :=
    isClosed_eq (by fun_prop) continuous_const
  have h6 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h7 : IsClosed {p : ℝ × ℝ × ℝ × ℝ |
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56} :=
    isClosed_le w.quarkE_cont continuous_const
  unfold lowSet Neutral
  exact (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))).inter h7

lemma lowSet_sub (w : World) :
    lowSet w ⊆ (Set.Icc (0:ℝ) 3) ×ˢ ((Set.Icc (0:ℝ) 3) ×ˢ
      ((Set.Icc (0:ℝ) 3) ×ˢ (Set.Icc (0:ℝ) 3))) := by
  intro p hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, _⟩ := mem_lowSet.mp hp
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩, ⟨h4, ?_⟩⟩ <;> linarith

lemma isCompact_lowSet (w : World) : IsCompact (lowSet w) :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset
    (isClosed_lowSet w) (lowSet_sub w)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨yu0, yd0, ys0, ye0, hn0, _, hlt0⟩ := h
  have hne : (lowSet w).Nonempty :=
    ⟨(yu0, yd0, ys0, ye0), mem_lowSet.mpr ⟨hn0, hlt0.le⟩⟩
  obtain ⟨q, hqK, hqmin⟩ := (isCompact_lowSet w).exists_isMinOn
    (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) hne (by fun_prop)
  obtain ⟨hqn, hqle⟩ := mem_lowSet.mp hqK
  have hpos : 0 < q.2.2.1 := by
    rcases lt_or_eq_of_le hqn.2.2.1 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hqn hqle
      have := w.ud_unstable _ _ _ hqn
      linarith
  refine ⟨q.2.2.1, hpos, ⟨q.1, q.2.1, q.2.2.2, hqn, hqle⟩, ?_⟩
  intro yu yd ys ye hn hle
  have hmem : (yu, yd, ys, ye) ∈ lowSet w := mem_lowSet.mpr ⟨hn, hle⟩
  exact isMinOn_iff.mp hqmin (yu, yd, ys, ye) hmem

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
  rintro ⟨ε, _, ⟨yu, yd, ye, _, hle⟩, _⟩
  change (940:ℝ) ≤ 930 at hle
  norm_num at hle
