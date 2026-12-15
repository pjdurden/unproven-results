-- @@ Hyp
/-
Model (natural units, energies in GeV).
Dvali's species bound: if `N` species couple to gravity, the true scale of
quantum gravity `Λ` satisfies `Λ^2 * N = M_P^2`, with `M_P` the observed Planck
mass (about 1.22e19 GeV). Black holes of mass near `Λ` are the smallest
semiclassical ones, so `Λ` is also the threshold for forming microscopic black holes.
These are modelling assumptions. The value of `N` is not fixed here.

Wild claim (Dvali–Redi): `N` is roughly 1e32, meaning within one order of
magnitude. Together with the species bound, this puts `Λ` near 1 TeV.
-/

structure World : Type where
  /-- observed (reduced-by-nothing) Planck mass, in GeV -/
  planckMass : ℝ
  /-- number of particle species that couple to gravity -/
  numSpecies : ℕ
  /-- true cutoff scale of quantum gravity, in GeV -/
  cutoff : ℝ
  /-- smallest energy at which microscopic black holes form, in GeV -/
  bhThreshold : ℝ
  planck_val : planckMass = 122 * 10 ^ 17
  species_pos : 0 < numSpecies
  cutoff_pos : 0 < cutoff
  /-- species bound: gravity's strength is shared among `N` species -/
  species_bound : cutoff ^ 2 * (numSpecies : ℝ) = planckMass ^ 2
  /-- microscopic black holes form at the quantum-gravity cutoff -/
  bh_at_cutoff : bhThreshold = cutoff

/-- The wild claim: roughly 1e32 gravitationally coupled species exist. -/
def Hypothesis (w : World) : Prop :=
  (10 : ℝ) ^ 31 ≤ (w.numSpecies : ℝ) ∧ (w.numSpecies : ℝ) ≤ (10 : ℝ) ^ 33

/-- A world with `N` species. Its cutoff is fixed by the species bound. -/
def mkWorld (N : ℕ) (hN : 0 < N) : World where
  planckMass := 122 * 10 ^ 17
  numSpecies := N
  cutoff := (122 * 10 ^ 17 : ℝ) / Real.sqrt (N : ℝ)
  bhThreshold := (122 * 10 ^ 17 : ℝ) / Real.sqrt (N : ℝ)
  planck_val := rfl
  species_pos := hN
  cutoff_pos := by
    have hs : 0 < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hN)
    exact div_pos (by norm_num) hs
  species_bound := by
    have h : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_pow, Real.sq_sqrt h]
    field_simp
  bh_at_cutoff := rfl

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨mkWorld (10 ^ 32) (by norm_num), ?_⟩
  dsimp only [Hypothesis, mkWorld]
  push_cast
  constructor <;> norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨mkWorld 1 (by norm_num), ?_⟩
  dsimp only [Hypothesis, mkWorld]
  push_cast
  norm_num

-- @@ Stmt
/-- Ten seconds in GeV^-1, using hbar = 6.58e-25 GeV s. -/
def tenSeconds : ℝ := 152 * 10 ^ 23

/-- Survival probability at time `t` of an equal superposition of two states at rest
with masses `a` and `b`. This is the squared modulus of
`(exp (-i a t) + exp (-i b t)) / 2`, written as real part squared plus
imaginary part squared. -/
def survival (a b t : ℝ) : ℝ :=
  ((Real.cos (a * t) + Real.cos (b * t)) / 2) ^ 2 +
    ((Real.sin (a * t) + Real.sin (b * t)) / 2) ^ 2

/-- An arbitrary assignment of masses to the species, all between 0 and the cutoff. -/
def IsSpectrum (w : World) (m : Fin w.numSpecies → ℝ) : Prop :=
  ∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff

/-- Species `i` has a different species `j` as a twin: their equal superposition keeps
survival probability at least 90 percent throughout the first ten seconds. -/
def HasTwin (w : World) (m : Fin w.numSpecies → ℝ) (i : Fin w.numSpecies) : Prop :=
  ∃ j : Fin w.numSpecies, j ≠ i ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ tenSeconds → 9 / 10 ≤ survival (m i) (m j) t

/-- For every mass spectrum below the cutoff, at most 1 species in 100 has no twin. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, IsSpectrum w m →
    100 * (Nat.card {i : Fin w.numSpecies // ¬ HasTwin w m i} : ℝ) ≤ (w.numSpecies : ℝ)

-- @@ Proof
lemma mul_div_self_aux {p q : ℝ} (hq : 0 < q) : q * (p / q) = p := by
  have hq' : q ≠ 0 := hq.ne'
  field_simp

lemma survival_eq (a b t : ℝ) :
    survival a b t = (1 + Real.cos ((a - b) * t)) / 2 := by
  unfold survival
  rw [sub_mul, Real.cos_sub]
  linear_combination (1 / 4) * Real.sin_sq_add_cos_sq (a * t) +
    (1 / 4) * Real.sin_sq_add_cos_sq (b * t)

/-- Nearly equal masses stay in step for ten seconds. -/
lemma close_survival {a b t : ℝ} (h : |a - b| ≤ 4 / 10 ^ 26) (ht0 : 0 ≤ t)
    (ht : t ≤ tenSeconds) : 9 / 10 ≤ survival a b t := by
  rw [survival_eq]
  have hx : |(a - b) * t| ≤ 61 / 100 := by
    rw [abs_mul, abs_of_nonneg ht0]
    calc |a - b| * t ≤ 4 / 10 ^ 26 * tenSeconds :=
          mul_le_mul h ht ht0 (by positivity)
      _ ≤ 61 / 100 := by
          unfold tenSeconds
          norm_num
  have hsq : ((a - b) * t) ^ 2 ≤ (61 / 100 : ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hc : 1 - ((a - b) * t) ^ 2 / 2 ≤ Real.cos ((a - b) * t) := by
    first
      | exact Real.one_sub_sq_div_two_le_cos
      | exact Real.one_sub_sq_div_two_le_cos _
  have hn : (61 / 100 : ℝ) ^ 2 ≤ 38 / 100 := by norm_num
  have hs2 : ((a - b) * t) ^ 2 ≤ 38 / 100 := le_trans hsq hn
  linarith

/-- Two masses in the same bin of width `d` differ by at most `d`. -/
lemma close_of_floor {a b d : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a / d⌋₊ = ⌊b / d⌋₊) : |a - b| ≤ d := by
  have a1 := Nat.floor_le (div_nonneg ha hd.le)
  have a2 := Nat.lt_floor_add_one (a / d)
  have b1 := Nat.floor_le (div_nonneg hb hd.le)
  have b2 := Nat.lt_floor_add_one (b / d)
  rw [h] at a1 a2
  have hd' : d ≠ 0 := hd.ne'
  have ea : a / d * d = a := by field_simp
  have eb : b / d * d = b := by field_simp
  rw [abs_le]
  constructor
  · have h1 : (b / d - a / d) * d ≤ 1 * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    rw [sub_mul, ea, eb] at h1
    linarith
  · have h1 : (a / d - b / d) * d ≤ 1 * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    rw [sub_mul, ea, eb] at h1
    linarith

lemma card_le_of_inj {α : Type} (f : α → ℕ) (n : ℕ) (hf : ∀ a, f a < n)
    (hinj : Function.Injective f) : Nat.card α ≤ n := by
  have h := Nat.card_le_card_of_injective (fun a => (⟨f a, hf a⟩ : Fin n))
    (fun a b hab => hinj (congrArg Fin.val hab))
  first
    | rwa [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
    | simpa using h

/-- At least `10^31` species force the cutoff below 3900 GeV. -/
lemma cutoff_le (w : World) (hN : (10 : ℝ) ^ 31 ≤ (w.numSpecies : ℝ)) :
    w.cutoff ≤ 3900 := by
  by_contra hlt
  have hlt' : 3900 < w.cutoff := not_le.mp hlt
  have h1 : (3900 : ℝ) ^ 2 ≤ w.cutoff ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlt'.le 2
  have h2 : (3900 : ℝ) ^ 2 * 10 ^ 31 ≤ w.cutoff ^ 2 * (w.numSpecies : ℝ) :=
    mul_le_mul h1 hN (by positivity) (by positivity)
  rw [w.species_bound, w.planck_val] at h2
  norm_num at h2

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hN, _⟩ := hw
  intro m hm
  have hc := cutoff_le w hN
  have hd : (0 : ℝ) < 4 / 10 ^ 26 := by positivity
  have hcard : Nat.card {i : Fin w.numSpecies // ¬ HasTwin w m i} ≤ 10 ^ 29 := by
    refine card_le_of_inj
      (fun i : {i : Fin w.numSpecies // ¬ HasTwin w m i} =>
        ⌊m i.1 / (4 / 10 ^ 26)⌋₊) _ ?_ ?_
    · intro i
      have h0 := (hm i.1).1
      have h1 := (hm i.1).2
      refine (Nat.floor_lt (div_nonneg h0 hd.le)).mpr ?_
      have e : ((10 ^ 29 : ℕ) : ℝ) = (10 : ℝ) ^ 29 := by norm_num
      rw [e, div_lt_iff₀ hd]
      calc m i.1 ≤ 3900 := le_trans h1 hc
        _ < (10 : ℝ) ^ 29 * (4 / 10 ^ 26) := by norm_num
    · intro i j hij
      by_contra hne
      have hclose : |m i.1 - m j.1| ≤ 4 / 10 ^ 26 :=
        close_of_floor hd (hm i.1).1 (hm j.1).1 hij
      have tw : HasTwin w m i.1 := by
        unfold HasTwin
        exact ⟨j.1, fun h => hne (Subtype.ext h.symm),
          fun t h0 h1 => close_survival hclose h0 h1⟩
      exact i.2 tw
  have h1 : (Nat.card {i : Fin w.numSpecies // ¬ HasTwin w m i} : ℝ) ≤ (10 : ℝ) ^ 29 := by
    exact_mod_cast hcard
  have h2 : (100 : ℝ) * 10 ^ 29 = 10 ^ 31 := by norm_num
  linarith

/-- Masses that are far enough apart reach opposite phase within ten seconds. -/
lemma bad_survival {a b : ℝ} (h : Real.pi ≤ |a - b| * tenSeconds) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ tenSeconds ∧ survival a b t = 0 := by
  have hpos : 0 < |a - b| := by
    rcases (abs_nonneg (a - b)).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at h
      exact absurd h (not_le.mpr Real.pi_pos)
  have htpos : 0 < Real.pi / |a - b| := div_pos Real.pi_pos hpos
  refine ⟨Real.pi / |a - b|, htpos.le, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith
  · have hx : |(a - b) * (Real.pi / |a - b|)| = Real.pi := by
      rw [abs_mul, abs_of_pos htpos]
      exact mul_div_self_aux hpos
    have hcos : Real.cos ((a - b) * (Real.pi / |a - b|)) = -1 := by
      rw [← Real.cos_abs, hx, Real.cos_pi]
    rw [survival_eq, hcos]
    norm_num

/-- A weaker converse: the result by itself forces more than `10^29` species. -/
theorem reverse_bound (w : World) (h : Result w) :
    (10 : ℝ) ^ 29 < (w.numSpecies : ℝ) := by
  by_contra hcon
  have hN : (w.numSpecies : ℝ) ≤ (10 : ℝ) ^ 29 := not_lt.mp hcon
  have hNpos : (0 : ℝ) < (w.numSpecies : ℝ) := by exact_mod_cast w.species_pos
  have hcut : 38000 ≤ w.cutoff := by
    by_contra hlt
    have hlt' : w.cutoff < 38000 := not_le.mp hlt
    have h1 : w.cutoff ^ 2 ≤ (38000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ w.cutoff_pos.le hlt'.le 2
    have h2 : w.cutoff ^ 2 * (w.numSpecies : ℝ) ≤ (38000 : ℝ) ^ 2 * 10 ^ 29 :=
      mul_le_mul h1 hN hNpos.le (by positivity)
    rw [w.species_bound, w.planck_val] at h2
    norm_num at h2
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = w.cutoff / (w.numSpecies : ℝ) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact div_pos w.cutoff_pos hNpos
  have hsN : (w.numSpecies : ℝ) * s = w.cutoff := by
    rw [hsdef]
    exact mul_div_self_aux hNpos
  have hslow : (38000 : ℝ) / 10 ^ 29 ≤ s := by
    rw [hsdef, le_div_iff₀ hNpos]
    calc (38000 : ℝ) / 10 ^ 29 * (w.numSpecies : ℝ)
        ≤ 38000 / 10 ^ 29 * 10 ^ 29 :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = 38000 := by norm_num
      _ ≤ w.cutoff := hcut
  have hT : 0 < tenSeconds := by
    unfold tenSeconds
    positivity
  have hsT : 4 ≤ s * tenSeconds := by
    calc (4 : ℝ) ≤ 38000 / 10 ^ 29 * tenSeconds := by
          unfold tenSeconds
          norm_num
      _ ≤ s * tenSeconds := mul_le_mul_of_nonneg_right hslow hT.le
  obtain ⟨m, hmdef⟩ : ∃ m : Fin w.numSpecies → ℝ, ∀ i, m i = (i.1 : ℝ) * s :=
    ⟨fun i => (i.1 : ℝ) * s, fun _ => rfl⟩
  have hm : IsSpectrum w m := by
    intro i
    have hi : (i.1 : ℝ) ≤ (w.numSpecies : ℝ) := by exact_mod_cast i.2.le
    rw [hmdef i]
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) hs.le
    · calc (i.1 : ℝ) * s ≤ (w.numSpecies : ℝ) * s :=
            mul_le_mul_of_nonneg_right hi hs.le
        _ = w.cutoff := hsN
  have hall : ∀ i, ¬ HasTwin w m i := by
    intro i htw
    unfold HasTwin at htw
    obtain ⟨j, hji, hj⟩ := htw
    have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
    have hone : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        exact le_abs.mpr (Or.inr (by linarith))
      · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        exact le_abs.mpr (Or.inl (by linarith))
    have hsep : s ≤ |m i - m j| := by
      rw [hmdef i, hmdef j, ← sub_mul, abs_mul, abs_of_pos hs]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ |(i.1 : ℝ) - (j.1 : ℝ)| * s := mul_le_mul_of_nonneg_right hone hs.le
    have hpi : Real.pi ≤ |m i - m j| * tenSeconds := by
      calc Real.pi ≤ 4 := Real.pi_le_four
        _ ≤ s * tenSeconds := hsT
        _ ≤ |m i - m j| * tenSeconds := mul_le_mul_of_nonneg_right hsep hT.le
    obtain ⟨t, ht0, ht1, hzero⟩ := bad_survival hpi
    have hbad := hj t ht0 ht1
    rw [hzero] at hbad
    norm_num at hbad
  have hcard : Nat.card {i : Fin w.numSpecies // ¬ HasTwin w m i} = w.numSpecies := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hfin := h m hm
  rw [hcard] at hfin
  linarith

/-- Even a world with `10^29` species violates the result. -/
theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (10 ^ 29) (by norm_num), fun h => ?_⟩
  have h2 : (10 : ℝ) ^ 29 < ((10 ^ 29 : ℕ) : ℝ) :=
    reverse_bound (mkWorld (10 ^ 29) (by norm_num)) h
  have e : ((10 ^ 29 : ℕ) : ℝ) = (10 : ℝ) ^ 29 := by norm_num
  rw [e] at h2
  exact lt_irrefl _ h2
