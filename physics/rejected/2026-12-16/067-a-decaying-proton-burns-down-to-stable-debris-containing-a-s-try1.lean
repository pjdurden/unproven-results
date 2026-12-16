-- @@ Hyp
/-- A toy particle-physics world. It has finitely many particle species, each with a mass
(MeV), an electric charge and a baryon number. Each decay channel `a → F` has a decay
rate. The modelling assumptions are: rates are nonnegative, the set of channels is
finite, decays have at least two bodies, decays conserve charge, and decays are
kinematically allowed. Baryon-number conservation is deliberately NOT assumed. Whether the
proton decays at all is also left open. -/
structure World : Type where
  n : ℕ
  mass : Fin n → ℝ
  charge : Fin n → ℤ
  baryon : Fin n → ℚ
  proton : Fin n
  proton_mass : mass proton = 938.272
  proton_charge : charge proton = 1
  proton_baryon : baryon proton = 1
  mass_nonneg : ∀ a, 0 ≤ mass a
  channels : Finset (Multiset (Fin n))
  rate : Fin n → Multiset (Fin n) → ℝ
  rate_nonneg : ∀ a F, 0 ≤ rate a F
  rate_supp : ∀ a F, F ∉ channels → rate a F = 0
  two_body : ∀ a F, 0 < rate a F → 2 ≤ Multiset.card F
  charge_cons : ∀ a F, 0 < rate a F → (F.map charge).sum = charge a
  kinematic : ∀ a F, 0 < rate a F → (F.map mass).sum < mass a

/-- Total decay width of species `a`. -/
def width (w : World) (a : Fin w.n) : ℝ := ∑ F ∈ w.channels, w.rate a F

/-- Probability that a particle of species `a` has not yet decayed at time `t`. -/
def survival (w : World) (a : Fin w.n) (t : ℝ) : ℝ := Real.exp (-(width w a * t))

/-- Proton decay. Every proton eventually decays: its survival probability tends to 0.
Baryon number is violated: some open proton decay channel changes the total baryon number. -/
def Hypothesis (w : World) : Prop :=
  Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0) ∧
  ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧ (F.map w.baryon).sum ≠ w.baryon w.proton

/-- Species: 0 = proton, 1 = positron, 2 = neutral pion. -/
def exMass : Fin 3 → ℝ := ![938.272, 0.511, 134.977]
def exCharge : Fin 3 → ℤ := ![1, 1, 0]
def exBaryon : Fin 3 → ℚ := ![1, 0, 0]
def exChan : Multiset (Fin 3) := {1, 2}

def exRate (r : ℝ) (a : Fin 3) (F : Multiset (Fin 3)) : ℝ :=
  if a = 0 ∧ F = exChan then r else 0

def exWorld (r : ℝ) (hr : 0 ≤ r) : World where
  n := 3
  mass := exMass
  charge := exCharge
  baryon := exBaryon
  proton := 0
  proton_mass := by simp [exMass]
  proton_charge := by simp [exCharge]
  proton_baryon := by simp [exBaryon]
  mass_nonneg := by
    intro a
    fin_cases a <;> norm_num [exMass]
  channels := {exChan}
  rate := exRate r
  rate_nonneg := by
    intro a F
    unfold exRate
    split_ifs <;> linarith
  rate_supp := by
    intro a F hF
    unfold exRate
    rw [if_neg]
    rintro ⟨_, rfl⟩
    exact hF (Finset.mem_singleton_self _)
  two_body := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · rw [hc.2]
      simp [exChan]
    · exact absurd h (lt_irrefl _)
  charge_cons := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [exChan, exCharge]
    · exact absurd h (lt_irrefl _)
  kinematic := by
    intro a F h
    unfold exRate at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      norm_num [exChan, exMass]
    · exact absurd h (lt_irrefl _)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨exWorld 1 zero_le_one, ?_, exChan, Finset.mem_singleton_self _, ?_, ?_⟩
  · have hw : width (exWorld 1 zero_le_one) (exWorld 1 zero_le_one).proton = 1 := by
      simp [width, exWorld, exRate]
    unfold survival
    rw [hw]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  · simp [exWorld, exRate]
  · simp [exWorld, exChan, exBaryon]

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨exWorld 0 le_rfl, ?_⟩
  rintro ⟨_, F, _, hF, _⟩
  simp [exWorld, exRate] at hF

-- @@ Stmt
/-- One decay: a single particle `a` is replaced by the products `F` of an open channel,
while the spectators `R` are untouched. -/
def Step (w : World) (S T : Multiset (Fin w.n)) : Prop :=
  ∃ (a : Fin w.n) (F R : Multiset (Fin w.n)), 0 < w.rate a F ∧ S = a ::ₘ R ∧ T = F + R

/-- A species is stable if its total decay width vanishes. -/
def Stable (w : World) (a : Fin w.n) : Prop := width w a = 0

/-- A collection of stable particles in which a decay cascade of one proton can end. -/
def Debris (w : World) (S : Multiset (Fin w.n)) : Prop :=
  Relation.ReflTransGen (Step w) ({w.proton} : Multiset (Fin w.n)) S ∧ ∀ x ∈ S, Stable w x

/-- Species `a` has an open decay channel that changes baryon number. -/
def Violates (w : World) (a : Fin w.n) : Prop :=
  ∃ F : Multiset (Fin w.n), 0 < w.rate a F ∧ (F.map w.baryon).sum ≠ w.baryon a

/-- The proton can burn to stable debris, with the baryon violation either recorded in the
debris or shared by a lighter species; and every possible debris is free of protons, has
charge one, contains a stable positive particle lighter than the proton, and contains a
stable particle lighter than half the proton. -/
def Result (w : World) : Prop :=
  (∃ S : Multiset (Fin w.n), Debris w S ∧
    ((S.map w.baryon).sum ≠ 1 ∨ ∃ b, w.mass b < w.mass w.proton ∧ Violates w b)) ∧
  ∀ S : Multiset (Fin w.n), Debris w S →
    w.proton ∉ S ∧
    (S.map w.charge).sum = 1 ∧
    (∃ x ∈ S, 0 < w.charge x ∧ w.mass x < 938.272) ∧
    (∃ y ∈ S, w.mass y < 469.136)

-- @@ Proof
theorem ms_ind {ι : Type} {p : Multiset ι → Prop} (h0 : p 0)
    (hc : ∀ (a : ι) (S : Multiset ι), p S → p (a ::ₘ S)) (S : Multiset ι) : p S :=
  Multiset.induction_on S h0 (by intros; apply hc; assumption)

theorem mem_le_sum {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Multiset ι) :
    0 ≤ (S.map f).sum ∧ ∀ x ∈ S, f x ≤ (S.map f).sum := by
  induction S using ms_ind with
  | h0 => simp
  | hc a S ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨add_nonneg (hf a) h0, ?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with hx | hx
    · rw [hx]
      linarith
    · have h2 := h1 x hx
      have h3 := hf a
      linarith

theorem card_mul_le {ι : Type} (f : ι → ℝ) (c : ℝ) (S : Multiset ι) :
    (∀ x ∈ S, c ≤ f x) → (Multiset.card S : ℝ) * c ≤ (S.map f).sum := by
  induction S using ms_ind with
  | h0 => simp
  | hc a S ih =>
    intro h
    have h1 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have h2 := h a (by simp)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    push_cast
    linarith

theorem exists_pos_of_sum {ι : Type} (f : ι → ℤ) (S : Multiset ι) :
    0 < (S.map f).sum → ∃ x ∈ S, 0 < f x := by
  induction S using ms_ind with
  | h0 => simp
  | hc a S ih =>
    intro h
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    by_cases ha : 0 < f a
    · exact ⟨a, by simp, ha⟩
    · have ha' := not_lt.mp ha
      obtain ⟨x, hx, hp⟩ := ih (by linarith)
      exact ⟨x, Multiset.mem_cons_of_mem hx, hp⟩

theorem step_inv {w : World} {S T : Multiset (Fin w.n)} (h : Step w S T) :
    (T.map w.charge).sum = (S.map w.charge).sum ∧
    (T.map w.mass).sum < (S.map w.mass).sum ∧
    Multiset.card S + 1 ≤ Multiset.card T := by
  obtain ⟨a, F, R, hr, rfl, rfl⟩ := h
  have h1 := w.charge_cons a F hr
  have h2 := w.kinematic a F hr
  have h3 := w.two_body a F hr
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons, h1]
  · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons]
    linarith
  · rw [Multiset.card_add, Multiset.card_cons]
    omega

theorem reach_inv {w : World} {S T : Multiset (Fin w.n)}
    (h : Relation.ReflTransGen (Step w) S T) :
    S = T ∨ ((T.map w.charge).sum = (S.map w.charge).sum ∧
      (T.map w.mass).sum < (S.map w.mass).sum ∧
      Multiset.card S + 1 ≤ Multiset.card T) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    obtain ⟨a1, a2, a3⟩ := step_inv hs
    rcases ih with h | ⟨b1, b2, b3⟩
    · rw [h]
      exact Or.inr ⟨a1, a2, a3⟩
    · exact Or.inr ⟨a1.trans b1, a2.trans b2, by omega⟩

theorem reach_add {w : World} {S T : Multiset (Fin w.n)} (R : Multiset (Fin w.n))
    (h : Relation.ReflTransGen (Step w) S T) :
    Relation.ReflTransGen (Step w) (S + R) (T + R) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine Relation.ReflTransGen.tail ih ?_
    obtain ⟨a, F, Q, hr, rfl, rfl⟩ := hs
    exact ⟨a, F, Q + R, hr, Multiset.cons_add a Q R, add_assoc F Q R⟩

theorem step_single {w : World} {a : Fin w.n} {F : Multiset (Fin w.n)}
    (h : 0 < w.rate a F) : Step w ({a} : Multiset (Fin w.n)) F :=
  ⟨a, F, 0, h, by simp, by simp⟩

theorem open_channel {w : World} {a : Fin w.n} (h : width w a ≠ 0) :
    ∃ F, 0 < w.rate a F := by
  by_contra hn
  push_neg at hn
  apply h
  unfold width
  exact Finset.sum_eq_zero (fun F _ => le_antisymm (hn F) (w.rate_nonneg a F))

/-- A species can burn completely to stable particles. -/
def Ash (w : World) (a : Fin w.n) : Prop :=
  ∃ T : Multiset (Fin w.n),
    Relation.ReflTransGen (Step w) ({a} : Multiset (Fin w.n)) T ∧ ∀ x ∈ T, Stable w x

theorem burn_many {w : World} (S : Multiset (Fin w.n)) :
    (∀ a ∈ S, Ash w a) →
    ∃ T : Multiset (Fin w.n),
      Relation.ReflTransGen (Step w) S T ∧ ∀ x ∈ T, Stable w x := by
  induction S using ms_ind with
  | h0 =>
    intro _
    exact ⟨0, Relation.ReflTransGen.refl, by simp⟩
  | hc a S ih =>
    intro h
    obtain ⟨T1, h1, s1⟩ := h a (by simp)
    obtain ⟨T2, h2, s2⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    refine ⟨T1 + T2, ?_, ?_⟩
    · have e1 := reach_add S h1
      have e2 := reach_add T1 h2
      rw [Multiset.singleton_add] at e1
      rw [add_comm S T1, add_comm T2 T1] at e2
      exact e1.trans e2
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact s1 x hx
      · exact s2 x hx

theorem burn_one (w : World) (a : Fin w.n) : Ash w a := by
  classical
  by_contra hbad
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun a : Fin w.n => ¬ Ash w a)) w.mass
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hbad⟩⟩
  have hm' := (Finset.mem_filter.mp hm).2
  apply hm'
  by_cases h0 : width w m = 0
  · refine ⟨{m}, Relation.ReflTransGen.refl, ?_⟩
    intro x hx
    rw [Multiset.mem_singleton.mp hx]
    exact h0
  · obtain ⟨F, hF⟩ := open_channel h0
    have hall : ∀ b ∈ F, Ash w b := by
      intro b hb
      by_contra hb'
      have h1 := hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩)
      have h2 := (mem_le_sum w.mass w.mass_nonneg F).2 b hb
      have h3 := w.kinematic m F hF
      linarith
    obtain ⟨T, hT, hs⟩ := burn_many F hall
    exact ⟨T, Relation.ReflTransGen.head (step_single hF) hT, hs⟩

theorem baryon_inv {w : World} {S T : Multiset (Fin w.n)} (M : ℝ)
    (hS : ∀ x ∈ S, w.mass x < M) (h : Relation.ReflTransGen (Step w) S T) :
    (∀ x ∈ T, w.mass x < M) ∧
    ((T.map w.baryon).sum = (S.map w.baryon).sum ∨
      ∃ b, w.mass b < M ∧ Violates w b) := by
  induction h with
  | refl => exact ⟨hS, Or.inl rfl⟩
  | tail _ hs ih =>
    obtain ⟨hb, hc⟩ := ih
    obtain ⟨a, F, R, hr, rfl, rfl⟩ := hs
    have ha : w.mass a < M := hb a (by simp)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · have h2 := (mem_le_sum w.mass w.mass_nonneg F).2 x hx
        have h3 := w.kinematic a F hr
        linarith
      · exact hb x (Multiset.mem_cons_of_mem hx)
    · by_cases hv : (F.map w.baryon).sum = w.baryon a
      · rcases hc with hc | hc
        · left
          rw [Multiset.map_cons, Multiset.sum_cons] at hc
          rw [Multiset.map_add, Multiset.sum_add, hv]
          exact hc
        · exact Or.inr hc
      · exact Or.inr ⟨a, ha, F, hr, hv⟩

theorem proton_unstable {w : World}
    (ht : Filter.Tendsto (survival w w.proton) Filter.atTop (nhds 0)) :
    width w w.proton ≠ 0 := by
  intro h0
  have hc : survival w w.proton = fun _ => (1 : ℝ) := by
    funext t
    simp [survival, h0]
  rw [hc] at ht
  have h1 : (0 : ℝ) = 1 := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at h1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨ht, F, _, hF, hB⟩
  have hp := proton_unstable ht
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT, hs⟩ := burn_many F (fun b _ => burn_one w b)
    refine ⟨T, ⟨Relation.ReflTransGen.head (step_single hF) hT, hs⟩, ?_⟩
    have hlt : ∀ x ∈ F, w.mass x < w.mass w.proton := by
      intro x hx
      have h2 := (mem_le_sum w.mass w.mass_nonneg F).2 x hx
      have h3 := w.kinematic w.proton F hF
      linarith
    rcases (baryon_inv (w.mass w.proton) hlt hT).2 with h | h
    · left
      rw [h]
      rw [w.proton_baryon] at hB
      exact hB
    · exact Or.inr h
  · rintro S ⟨hR, hs⟩
    have hnp : w.proton ∉ S := fun h => hp (hs _ h)
    rcases reach_inv hR with h | ⟨h1, h2, h3⟩
    · exfalso
      apply hnp
      rw [← h]
      exact Multiset.mem_singleton.mpr rfl
    · rw [Multiset.map_singleton, Multiset.sum_singleton] at h1 h2
      rw [Multiset.card_singleton] at h3
      rw [w.proton_charge] at h1
      rw [w.proton_mass] at h2
      refine ⟨hnp, h1, ?_, ?_⟩
      · obtain ⟨x, hx, hc⟩ := exists_pos_of_sum w.charge S (by rw [h1]; norm_num)
        have h4 := (mem_le_sum w.mass w.mass_nonneg S).2 x hx
        exact ⟨x, hx, hc, by linarith⟩
      · by_contra hn
        push_neg at hn
        have h4 := card_mul_le w.mass 469.136 S hn
        have h3' : 2 ≤ Multiset.card S := by omega
        have h5 : (2 : ℝ) ≤ (Multiset.card S : ℝ) := by exact_mod_cast h3'
        have h6 : (2 : ℝ) * 469.136 ≤ (Multiset.card S : ℝ) * 469.136 :=
          mul_le_mul_of_nonneg_right h5 (by norm_num)
        have h7 : (2 : ℝ) * 469.136 = 938.272 := by norm_num
        linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨exWorld 0 le_rfl, ?_⟩
  rintro ⟨_, h⟩
  have hw : ∀ x, width (exWorld 0 le_rfl) x = 0 := by
    intro x
    unfold width
    apply Finset.sum_eq_zero
    intro F _
    change exRate 0 x F = 0
    unfold exRate
    split_ifs <;> rfl
  have hd : Debris (exWorld 0 le_rfl) {(exWorld 0 le_rfl).proton} :=
    ⟨Relation.ReflTransGen.refl, fun x _ => hw x⟩
  exact (h _ hd).1 (Multiset.mem_singleton.mpr rfl)
