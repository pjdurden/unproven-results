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
/-- Every bound nucleus is exactly energy-degenerate with some neutral bulk quark matter
composition containing strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A

-- @@ Proof
lemma neutral_mix {a b c d a' b' c' d' t : ℝ} (h : Neutral a b c d) (h' : Neutral a' b' c' d')
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Neutral (a + t * (a' - a)) (b + t * (b' - b)) (c + t * (c' - c)) (d + t * (d' - d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h'
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hs h1, mul_nonneg ht0 k1]
  · nlinarith [mul_nonneg hs h2, mul_nonneg ht0 k2]
  · nlinarith [mul_nonneg hs h3, mul_nonneg ht0 k3]
  · nlinarith [mul_nonneg hs h4, mul_nonneg ht0 k4]
  · linear_combination (1 - t) * h5 + t * k5
  · linear_combination (1 - t) * h6 + t * k6

lemma degenerate (w : World) {u0 d0 e0 u1 d1 s1 e1 E : ℝ}
    (hn0 : Neutral u0 d0 0 e0) (hn1 : Neutral u1 d1 s1 e1) (hs1 : 0 < s1)
    (hlo : w.quarkE u1 d1 s1 e1 ≤ E) (hhi : E < w.quarkE u0 d0 0 e0) :
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = E := by
  have hc : Continuous (fun t : ℝ => w.quarkE (u0 + t * (u1 - u0)) (d0 + t * (d1 - d0))
      (0 + t * (s1 - 0)) (e0 + t * (e1 - e0))) := by
    have hg : Continuous (fun t : ℝ => (u0 + t * (u1 - u0), d0 + t * (d1 - d0),
        0 + t * (s1 - 0), e0 + t * (e1 - e0))) := by fun_prop
    exact w.quarkE_cont.comp hg
  have hivt := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
  have hmem : E ∈ Set.Icc
      ((fun t : ℝ => w.quarkE (u0 + t * (u1 - u0)) (d0 + t * (d1 - d0))
        (0 + t * (s1 - 0)) (e0 + t * (e1 - e0))) 1)
      ((fun t : ℝ => w.quarkE (u0 + t * (u1 - u0)) (d0 + t * (d1 - d0))
        (0 + t * (s1 - 0)) (e0 + t * (e1 - e0))) 0) := by
    refine ⟨?_, ?_⟩
    · show w.quarkE (u0 + 1 * (u1 - u0)) (d0 + 1 * (d1 - d0)) (0 + 1 * (s1 - 0))
        (e0 + 1 * (e1 - e0)) ≤ E
      rw [show u0 + 1 * (u1 - u0) = u1 by ring, show d0 + 1 * (d1 - d0) = d1 by ring,
        show (0:ℝ) + 1 * (s1 - 0) = s1 by ring, show e0 + 1 * (e1 - e0) = e1 by ring]
      exact hlo
    · show E ≤ w.quarkE (u0 + 0 * (u1 - u0)) (d0 + 0 * (d1 - d0)) (0 + 0 * (s1 - 0))
        (e0 + 0 * (e1 - e0))
      rw [show u0 + 0 * (u1 - u0) = u0 by ring, show d0 + 0 * (d1 - d0) = d0 by ring,
        show (0:ℝ) + 0 * (s1 - 0) = 0 by ring, show e0 + 0 * (e1 - e0) = e0 by ring]
      exact hhi.le
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ := hivt hmem
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have h' : w.quarkE (u0 + 0 * (u1 - u0)) (d0 + 0 * (d1 - d0)) (0 + 0 * (s1 - 0))
          (e0 + 0 * (e1 - e0)) = E := hft
      rw [show u0 + 0 * (u1 - u0) = u0 by ring, show d0 + 0 * (d1 - d0) = d0 by ring,
        show (0:ℝ) + 0 * (s1 - 0) = 0 by ring, show e0 + 0 * (e1 - e0) = e0 by ring] at h'
      linarith
  refine ⟨_, _, _, _, neutral_mix hn0 hn1 ht0 ht1, ?_, hft⟩
  rw [show (0:ℝ) + t * (s1 - 0) = t * s1 by ring]
  exact mul_pos htpos hs1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h Z A hb
  obtain ⟨u1, d1, s1, e1, hn1, hs1, hbelow, _⟩ := metastable w h
  obtain ⟨hA, hZ⟩ := w.bound_valid Z A hb
  exact degenerate w (atom_neutral Z A hA hZ) hn1 hs1 (hbelow Z A hb).le
    (w.atom_stable Z A hb)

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
  intro hR
  obtain ⟨_, _, _, _, _, _, heq⟩ := hR 26 56 ⟨by norm_num, by norm_num⟩
  change (940:ℝ) = 930 at heq
  norm_num at heq
