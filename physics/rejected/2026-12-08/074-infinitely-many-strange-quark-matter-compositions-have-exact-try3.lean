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
/-- Neutral bulk quark-matter compositions `(yu, yd, ys, ye)` whose energy per baryon equals
that of ⁵⁶Fe. -/
def ironDegenerate (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 = w.nucE 26 56}

/-- There are infinitely many neutral quark-matter compositions exactly degenerate with iron,
and every one of them contains strange quarks. -/
def Result (w : World) : Prop :=
  (ironDegenerate w).Infinite ∧ ∀ p ∈ ironDegenerate w, 0 < p.2.2.1

-- @@ Proof
lemma path_neutral {u a b c d t : ℝ} (hu1 : 1 ≤ u) (hu3 : u ≤ 3)
    (hG : Neutral a b c d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Neutral ((1 - t) * u + t * a) ((1 - t) * (3 - u) + t * b) (t * c)
      ((1 - t) * (u - 1) + t * d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨add_nonneg (mul_nonneg hs (by linarith)) (mul_nonneg ht0 h1),
    add_nonneg (mul_nonneg hs (by linarith)) (mul_nonneg ht0 h2),
    mul_nonneg ht0 h3,
    add_nonneg (mul_nonneg hs (by linarith)) (mul_nonneg ht0 h4), ?_, ?_⟩
  · linear_combination t * h5
  · linear_combination t * h6

def pathE (w : World) (u a b c d t : ℝ) : ℝ :=
  w.quarkE ((1 - t) * u + t * a) ((1 - t) * (3 - u) + t * b) (t * c)
    ((1 - t) * (u - 1) + t * d)

lemma pathE_cont (w : World) (u a b c d : ℝ) :
    Continuous (fun t => pathE w u a b c d t) := by
  have hg : Continuous (fun t : ℝ => ((1 - t) * u + t * a, (1 - t) * (3 - u) + t * b, t * c,
      (1 - t) * (u - 1) + t * d)) := by fun_prop
  exact w.quarkE_cont.comp hg

lemma pathE_zero (w : World) (u a b c d : ℝ) :
    pathE w u a b c d 0 = w.quarkE u (3 - u) 0 (u - 1) := by
  unfold pathE
  congr 1 <;> ring

lemma pathE_one (w : World) (u a b c d : ℝ) :
    pathE w u a b c d 1 = w.quarkE a b c d := by
  unfold pathE
  congr 1 <;> ring

lemma degenerate_strange (w : World) : ∀ p ∈ ironDegenerate w, 0 < p.2.2.1 := by
  intro p hp
  simp only [ironDegenerate, Set.mem_setOf_eq] at hp
  obtain ⟨hn, he⟩ := hp
  by_contra hc'
  have h0 : p.2.2.1 = 0 := le_antisymm (not_lt.mp hc') hn.2.2.1
  have hn' := hn
  rw [h0] at hn'
  have := w.ud_unstable p.1 p.2.1 p.2.2.2 hn'
  rw [h0] at he
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨a, b, c, d, hG, _, hlt⟩ := h
  have hc : 0 < c := by
    by_contra hc'
    have h0 : c = 0 := le_antisymm (not_lt.mp hc') hG.2.2.1
    have hG' := hG
    rw [h0] at hG'
    have := w.ud_unstable a b d hG'
    rw [h0] at hlt
    linarith
  have hcne : c ≠ 0 := ne_of_gt hc
  have hsub : Set.Icc (1:ℝ) 3 ⊆
      (fun p : ℝ × ℝ × ℝ × ℝ => (p.1 - p.2.2.1 / c * a) / (1 - p.2.2.1 / c)) ''
        ironDegenerate w := by
    intro u hu
    obtain ⟨hu1, hu3⟩ := hu
    have hS : Neutral u (3 - u) 0 (u - 1) :=
      ⟨by linarith, by linarith, le_refl _, by linarith, by ring, by ring⟩
    have hf0 : w.nucE 26 56 < pathE w u a b c d 0 := by
      rw [pathE_zero]; exact w.ud_unstable _ _ _ hS
    have hf1 : pathE w u a b c d 1 < w.nucE 26 56 := by
      rw [pathE_one]; exact hlt
    have hmem : w.nucE 26 56 ∈ Set.Icc (pathE w u a b c d 1) (pathE w u a b c d 0) :=
      ⟨hf1.le, hf0.le⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ :=
      intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
        (pathE_cont w u a b c d).continuousOn hmem
    have ht1' : t < 1 := by
      rcases lt_or_eq_of_le ht1 with h' | h'
      · exact h'
      · exfalso
        have hft' : pathE w u a b c d t = w.nucE 26 56 := hft
        rw [h'] at hft'
        linarith
    refine ⟨((1 - t) * u + t * a, (1 - t) * (3 - u) + t * b, t * c,
      (1 - t) * (u - 1) + t * d), ?_, ?_⟩
    · simp only [ironDegenerate, Set.mem_setOf_eq]
      exact ⟨path_neutral hu1 hu3 hG ht0 ht1, hft⟩
    · show ((1 - t) * u + t * a - t * c / c * a) / (1 - t * c / c) = u
      have htc : t * c / c = t := by field_simp
      rw [htc]
      have hne : (1 - t) ≠ 0 := by
        have : (0:ℝ) < 1 - t := by linarith
        exact ne_of_gt this
      rw [div_eq_iff hne]
      ring
  have hinf : (Set.Icc (1:ℝ) 3).Infinite := Set.Icc_infinite (by norm_num)
  exact ⟨Set.Infinite.of_image _ (hinf.mono hsub), degenerate_strange w⟩

def flatWorld : World where
  nucE := fun _ _ => 930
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
    norm_num

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨flatWorld, ?_⟩
  rintro ⟨hinf, _⟩
  have hempty : ironDegenerate flatWorld = ∅ := by
    ext p
    simp only [ironDegenerate, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h
    change (940:ℝ) = 930 at h
    norm_num at h
  exact hinf (by rw [hempty]; exact Set.finite_empty)
