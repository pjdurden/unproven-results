-- @@ Hyp
/-! # Hypothesis 69: quarks and leptons are composite (preons; Pati–Salam 1974)

Model. The observed fermions are `Fin 3 × Fin 4`: one of 3 generations, and one of four
types in each generation (0 = up-type quark, 1 = down-type quark,
2 = charged lepton, 3 = neutrino). Each type has its observed electric charge.

A `World` gives a finite list of the theory's truly basic fields (`nBasic` species,
each with a charge). It says what each observed fermion is made of, as a multiset of
basic fields. It also gives masses and a spatial size ("radius"). The fields are only
modelling assumptions:
* every fermion is made of something;
* charge adds up over the constituents;
* a fermion has zero size exactly when it is a single basic field, so it is pointlike
  exactly when it is elementary.

Some theories satisfy these assumptions, and so does the Standard Model's own picture.
The assumptions do **not** say that anything is composite.

Hypothesis (preons). Every quark and lepton is a bound state of at least two
constituents. All of them are built from a set of basic species that is *smaller* than
the set of quark and lepton species ("fewer, more basic particles").
-/

abbrev Fermion := Fin 3 × Fin 4

/-- Observed electric charges (units of e) of up quark, down quark, charged lepton, neutrino. -/
def smCharge : Fin 4 → ℚ := ![2/3, -1/3, -1, 0]

structure World where
  /-- number of species of truly basic fields in this world -/
  nBasic : ℕ
  /-- electric charge of each basic species -/
  basicCharge : Fin nBasic → ℚ
  /-- constituent content of each observed quark/lepton -/
  content : Fermion → Multiset (Fin nBasic)
  content_ne : ∀ f, content f ≠ 0
  /-- charge is additive over constituents -/
  charge_add : ∀ f, ((content f).map basicCharge).sum = smCharge f.2
  /-- physical masses -/
  mass : Fermion → ℝ
  mass_nonneg : ∀ f, 0 ≤ mass f
  /-- spatial extent (≈ inverse compositeness scale 1/Λ); 0 means pointlike -/
  radius : Fermion → ℝ
  radius_nonneg : ∀ f, 0 ≤ radius f
  pointlike_iff : ∀ f, radius f = 0 ↔ Multiset.card (content f) = 1

/-- Basic species actually used to build the quarks and leptons. -/
def constituentsUsed (w : World) : Finset (Fin w.nBasic) :=
  Finset.univ.biUnion (fun f => (w.content f).toFinset)

/-- Preon hypothesis: every quark and lepton is a bound state (≥ 2 constituents), built
from fewer basic species than there are quark/lepton species. -/
def Hypothesis (w : World) : Prop :=
  (∀ f : Fermion, 2 ≤ Multiset.card (w.content f)) ∧
  (constituentsUsed w).card < Fintype.card Fermion

/-! A rishon-type witness (T = 0, V = 1, T̄ = 2, V̄ = 3): u = TTV, d = T̄V̄V̄,
e⁻ = T̄T̄T̄, ν = V̄V̄V̄; every generation has the same content (excitations). -/
def rishonContent : Fin 4 → Multiset (Fin 4) :=
  ![{0, 0, 1}, {2, 3, 3}, {2, 2, 2}, {3, 3, 3}]

def rishonWorld : World where
  nBasic := 4
  basicCharge := ![1/3, 0, -1/3, 0]
  content f := rishonContent f.2
  content_ne := by
    rintro ⟨g, i⟩; fin_cases i <;> simp [rishonContent]
  charge_add := by
    rintro ⟨g, i⟩; fin_cases i <;> simp [rishonContent, smCharge] <;> norm_num
  mass _ := 0
  mass_nonneg _ := le_rfl
  radius _ := 1
  radius_nonneg _ := zero_le_one
  pointlike_iff := by
    rintro ⟨g, i⟩; fin_cases i <;> simp [rishonContent]

/-- Standard-Model-like world: every quark and lepton is its own pointlike basic field. -/
def elementaryWorld : World where
  nBasic := 3 * 4
  basicCharge b := smCharge (finProdFinEquiv.symm b).2
  content f := {finProdFinEquiv f}
  content_ne _ := by simp
  charge_add _ := by simp
  mass _ := 0
  mass_nonneg _ := le_rfl
  radius _ := 0
  radius_nonneg _ := le_rfl
  pointlike_iff _ := by simp

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨rishonWorld, ?_, ?_⟩
  · rintro ⟨g, i⟩
    fin_cases i <;> simp [rishonWorld, rishonContent]
  · refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
    show 4 < Fintype.card (Fin 3 × Fin 4)
    simp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨elementaryWorld, ?_⟩
  intro h
  have := h.1 (0, 0)
  simp [elementaryWorld] at this

-- @@ Stmt
/-- Every quark and lepton (charge Q) contains a constituent with |charge| ≤ |Q|/2,
or contains two constituents of opposite charge sign. -/
def Result (w : World) : Prop :=
  ∀ f : Fermion,
    (∃ b ∈ w.content f, |w.basicCharge b| ≤ |smCharge f.2| / 2) ∨
    (∃ b ∈ w.content f, ∃ c ∈ w.content f, w.basicCharge b < 0 ∧ 0 < w.basicCharge c)

-- @@ Proof
theorem sum_nonpos' (r : Multiset ℚ) (h : ∀ x ∈ r, x ≤ 0) : r.sum ≤ 0 := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

theorem sum_nonneg' (r : Multiset ℚ) (h : ∀ x ∈ r, 0 ≤ x) : 0 ≤ r.sum := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

theorem charge_split (m : Multiset ℚ) (h2 : 2 ≤ Multiset.card m) :
    (∃ x ∈ m, |x| ≤ |m.sum| / 2) ∨ ((∃ x ∈ m, x < 0) ∧ (∃ y ∈ m, 0 < y)) := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card m)
  obtain ⟨m1, hm1⟩ := Multiset.exists_cons_of_mem ha
  have h1 : 0 < Multiset.card m1 := by
    rw [hm1, Multiset.card_cons] at h2; omega
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp h1
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hb
  have hsum : m.sum = a + b + r.sum := by
    rw [hm1, hr, Multiset.sum_cons, Multiset.sum_cons]; ring
  have hbm : b ∈ m := by rw [hm1]; exact Multiset.mem_cons_of_mem hb
  have hrm : ∀ x ∈ r, x ∈ m := fun x hx => by
    rw [hm1, hr]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
  by_cases hneg : ∃ x ∈ m, x < 0
  · by_cases hpos : ∃ y ∈ m, 0 < y
    · exact Or.inr ⟨hneg, hpos⟩
    · push_neg at hpos
      left
      by_contra hc
      push_neg at hc
      have hr0 : r.sum ≤ 0 := sum_nonpos' r (fun x hx => hpos x (hrm x hx))
      have ha0 : a ≤ 0 := hpos a ha
      have hb0 : b ≤ 0 := hpos b hbm
      have hS : m.sum ≤ 0 := by rw [hsum]; linarith
      have e1 := hc a ha
      have e2 := hc b hbm
      rw [abs_of_nonpos ha0, abs_of_nonpos hS, hsum] at e1
      rw [abs_of_nonpos hb0, abs_of_nonpos hS, hsum] at e2
      linarith
  · push_neg at hneg
    left
    by_contra hc
    push_neg at hc
    have hr0 : 0 ≤ r.sum := sum_nonneg' r (fun x hx => hneg x (hrm x hx))
    have ha0 : 0 ≤ a := hneg a ha
    have hb0 : 0 ≤ b := hneg b hbm
    have hS : 0 ≤ m.sum := by rw [hsum]; linarith
    have e1 := hc a ha
    have e2 := hc b hbm
    rw [abs_of_nonneg ha0, abs_of_nonneg hS, hsum] at e1
    rw [abs_of_nonneg hb0, abs_of_nonneg hS, hsum] at e2
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw f
  have h := charge_split ((w.content f).map w.basicCharge)
    (by rw [Multiset.card_map]; exact hw.1 f)
  rw [w.charge_add f] at h
  rcases h with ⟨x, hx, hle⟩ | ⟨⟨x, hx, hxn⟩, ⟨y, hy, hyp⟩⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    exact Or.inl ⟨b, hb, hle⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hy
    exact Or.inr ⟨b, hb, c, hc, hxn, hyp⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨elementaryWorld, fun h => ?_⟩
  have hq : elementaryWorld.basicCharge (finProdFinEquiv ((0 : Fin 3), (2 : Fin 4))) = -1 := by
    show smCharge (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 3), (2 : Fin 4)))).2 = -1
    rw [Equiv.symm_apply_apply]
    simp [smCharge]
  have hsm : smCharge ((0 : Fin 3), (2 : Fin 4)).2 = -1 := by
    simp [smCharge]
  rcases h ((0 : Fin 3), (2 : Fin 4)) with ⟨b, hb, hle⟩ | ⟨b, hb, c, hc, hneg, hpos⟩
  · have hb' : b = finProdFinEquiv ((0 : Fin 3), (2 : Fin 4)) := Multiset.mem_singleton.mp hb
    have hval : elementaryWorld.basicCharge b = -1 := by rw [hb']; exact hq
    rw [hval, hsm] at hle
    norm_num at hle
  · have hc' : c = finProdFinEquiv ((0 : Fin 3), (2 : Fin 4)) := Multiset.mem_singleton.mp hc
    have hval : elementaryWorld.basicCharge c = -1 := by rw [hc']; exact hq
    rw [hval] at hpos
    norm_num at hpos
